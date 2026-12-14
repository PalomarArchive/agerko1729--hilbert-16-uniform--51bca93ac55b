module

public import Hilbert16.Flags.Graph
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# Uniformity for holomorphic tests

Samples include arbitrary real heights in the entire forward range
and arbitrary background tests satisfying the same bounds. The filter
on samples only requires their anchors to recede.
-/

open Filter Asymptotics Set Function Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace Hilbert16.Flags

@[simp] theorem point_re (u v : ℝ) : (point u v).re = u := by simp [point]
@[simp] theorem point_im (u v : ℝ) : (point u v).im = v := by simp [point]
@[simp] theorem point_re_im (s : ℂ) : point s.re s.im = s := Complex.ext (point_re ..) (point_im ..)
theorem point_neg (u v : ℝ) : point u (-v) = conj (point u v) := by simp [point]

theorem hasDerivAt_point {f : ℂ → ℂ} {u v : ℝ} (h : DifferentiableAt ℂ f (point u v)) :
    HasDerivAt (fun t => f (point u t)) (I * deriv f (point u v)) v :=
  h.hasDerivAt.scomp v (point_deriv u v)

theorem correction_conj {z : ℂ} (hz : 0 < z.re) (K : ℝ) :
    correction K (conj z) = conj (correction K z) := by
  have ha := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have h : z.arg ≠ Real.pi := ne_of_lt (lt_of_le_of_lt (le_abs_self _)
    (ha.trans (by linarith [Real.pi_pos])))
  simp [correction, ← exp_conj, log_conj _ h]

def window (B : ℝ) := {z : ℂ | -B-1 < z.re ∧ |z.im| < 1}

theorem real_mem_window {u B : ℝ} (hu : -B ≤ u) : (u:ℂ) ∈ window B := by
  simpa [window] using (show -B-1 < u from by linarith)

namespace Layout

variable {α β : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {i : Fin (n+1)} {B M : ℝ} {b : Fin (n+1) → ℂ → ℂ} {s : ℂ}

private theorem iter_conj (m : ℕ) (x : ℂ) :
    (Complex.exp^[m]) (conj x) = conj ((Complex.exp^[m]) x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply', iterate_succ_apply', ih, exp_conj]

theorem rule_conj (a : α) (i : Fin (n+1)) (b s : ℂ) (F : Fin (n+1) → ℂ) :
    L.rule a i (conj b) (conj s) (conj ∘ F) = conj (L.rule a i b s F) := by
  unfold rule
  split_ifs <;> simp [← exp_conj, ← iter_conj]

theorem path_conj (a : α) (hb : ∀ i, L.dep i → b i (conj s) = conj (b i s)) (i : Fin (n+1)) :
    L.path a b i (conj s) = conj (L.path a b i s) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [L.path_rule a b i (conj s), L.path_rule a b i s, ← L.rule_conj]
    exact L.rule_congr (hb i) fun j hj _ => ih j hj

theorem sideFn_conj (a : α) (hb : ∀ i, L.dep i → b i (conj s) = conj (b i s))
    (hp : 0 < (L.path a b i s).re) (A K : ℝ) :
    L.sideFn a b i A K (conj s) = conj (L.sideFn a b i A K s) := by
  simp [sideFn, L.path_conj a hb, exp_conj, correction_conj hp K]

/-- First-order test bounds on a fixed strip containing the forward ray. -/
structure Holo (B M : ℝ) (b : Fin (n+1) → ℂ → ℂ) : Prop where
  analytic : ∀ s ∈ window B, ∀ i, L.dep i → AnalyticAt ℂ (b i) s
  symmetric : ∀ s ∈ window B, ∀ i, L.dep i → b i (conj s) = conj (b i s)
  bounded : ∀ s ∈ window B, ∀ i, L.dep i → ‖b i s‖ ≤ M
  rate : ∀ s ∈ window B, ∀ i, L.dep i → ‖deriv (b i) s‖ ≤ M

theorem Holo.real {L : Layout f l n} (h : L.Holo B M b) {u : ℝ} (hu : (u:ℂ) ∈ window B)
    (i : Fin (n+1)) (hi : L.dep i) : (b i u).im = 0 := by
  have he := congrArg Complex.im (h.symmetric _ hu i hi)
  rw [conj_ofReal, conj_im] at he
  linarith

abbrev Packet (B M : ℝ) := α × {b // L.Holo B M b} × Ici (-B)

abbrev packets (B M : ℝ) : Filter (L.Packet B M) := comap Prod.fst l

theorem packets_iff {P : L.Packet B M → Prop} :
    (∀ᶠ p in L.packets B M, P p) ↔
      ∀ᶠ a in l, ∀ b (h : L.Holo B M b) u (hu : -B ≤ u), P (a,⟨b,h⟩,⟨u,hu⟩) := by
  rw [packets, eventually_comap]
  constructor
  · exact fun h => h.mono fun a ha b hb u hu => ha (a,⟨b,hb⟩,⟨u,hu⟩) rfl
  intro h
  filter_upwards [h] with a ha
  rintro ⟨a',⟨b,hb⟩,⟨u,hu⟩⟩ rfl
  exact ha b hb u hu

def forward (B M : ℝ) : L.Ray (L.packets B M) where
  anchor p := p.1
  far := .inl tendsto_comap
  height p := p.2.2.1
  backstep := B
  lower := Eventually.of_forall fun p => p.2.2.2
  test p := p.2.1.1
  real p := p.2.1.2.real (real_mem_window p.2.2.2)
  bounded i hi := by
    refine IsBigO.of_bound M (Eventually.of_forall fun p => ?_)
    rw [norm_one, mul_one]
    exact (abs_re_le_norm _).trans (p.2.1.2.bounded _ (real_mem_window p.2.2.2) i hi)

theorem forward_smooth (B M : ℝ) : (L.forward B M).Smooth := by
  let R := L.forward B M
  have hd : ∀ p : L.Packet B M, ∀ i, L.dep i →
      HasDerivAt (R.bgFn i p) (deriv (R.test p i) (R.height p)).re (R.height p) :=
    fun p i hi => (p.2.1.2.analytic _ (real_mem_window p.2.2.2) i hi).differentiableAt.hasDerivAt.real_of_complex
  refine ⟨Eventually.of_forall fun p => ?_,
    Eventually.of_forall fun p i hi => (hd _ _ hi).differentiableAt, fun i hi => ?_⟩
  · have hu : -B-1 < R.height p := (real_mem_window p.2.2.2).1
    exact (eventually_gt_nhds hu).mono fun u hu => p.2.1.2.real (by simpa [window] using hu)
  refine IsBigO.of_bound M (Eventually.of_forall fun p => ?_)
  rw [Ray.bgD, (hd p i hi).deriv, norm_one, mul_one]
  exact (abs_re_le_norm _).trans (p.2.1.2.rate _ (real_mem_window p.2.2.2) i hi)

theorem forward_window [l.NeBot] {w : L.Packet B M → ℝ}
    (hw : Width (L.packets B M) w ((L.forward B M).D i)) :
    ∀ᶠ p in slab (L.packets B M) w, point ((L.forward B M).height p.1) p.2 ∈ window B := by
  have hh := hw.zero ((L.forward_smooth B M).D_grows i)
  filter_upwards [slab_width, slab_fst.eventually (hh.eventually (gt_mem_nhds one_pos))]
    with p hp hw
  rw [window, mem_ofPred_eq, point_re, point_im]
  exact ⟨(real_mem_window p.1.2.2.2).1,hp.trans_lt hw⟩

theorem forward_controlled [l.NeBot] {w : L.Packet B M → ℝ}
    (hw : Width (L.packets B M) w ((L.forward B M).D i)) :
    (L.forward B M).Controlled w i := by
  let R := L.forward B M
  have hh : ∀ᶠ p in slab (L.packets B M) w, ∀ j, L.dep j →
      DifferentiableAt ℝ (R.B j p.1) p.2 ∧ ‖slope (R.B j) p‖ ≤ M := by
    filter_upwards [L.forward_window hw] with p hp j hj
    have hd := hasDerivAt_point (p.1.2.1.2.analytic _ hp j hj).differentiableAt
    refine ⟨hd.differentiableAt, ?_⟩
    rw [show slope (R.B j) p = _ from hd.deriv, norm_mul, norm_I, one_mul]
    exact p.1.2.1.2.rate _ hp j hj
  refine ⟨fun j _ hj => hh.mono fun _ hp => (hp j hj).1, fun j _ hj => IsBigO.of_bound M ?_⟩
  filter_upwards [hh] with p hp
  rw [norm_one, mul_one]
  exact (hp j hj).2

abbrev rate (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (u : ℝ) :=
  deriv (L.realPath a b i) u

abbrev phase (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (u v : ℝ) :=
  (L.path a b i (point u v)).im

abbrev sideRe (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (A K u v : ℝ) :=
  (L.sideFn a b i A K (point u v)).re

/-- Uniformly along the forward ray and in the tests. -/
theorem holomorphic_strip [l.NeBot] (B M C : ℝ) (i : Fin (n+1)) :
    ∀ᶠ a in l, ∀ b, L.Holo B M b → ∀ u, -B ≤ u → ∀ v, |v| ≤ C / L.rate a b i u →
      point u v ∈ window B ∧ 0 < (L.path a b i (point u v)).re ∧
        ∀ j ≤ i, AnalyticAt ℂ (L.path a b j) (point u v) := by
  let R := L.forward B M
  have h := L.forward_smooth B M
  have hw := h.width C i
  have hb := L.forward_controlled hw
  have hs := L.forward_window hw
  have ha := h.analytic_slab hw hb (hs.mono fun p hp j _ hj => p.1.2.1.2.analytic _ hp j hj)
  have hp := (h.angular _ hw hb).value.norm_bounds (R.grows i).1 hw 1
  have hh := L.packets_iff.mp (slab_iff.mp (hs.and (hp.and ha)))
  filter_upwards [hh] with a ha b hb u hu v hv
  obtain ⟨hs,hp,ha⟩ := ha b hb u hu v hv
  exact ⟨hs,zero_lt_one.trans_le hp.1,ha⟩

theorem holomorphic_sides [l.NeBot] (B M : ℝ) {C A ε : ℝ} (hc : Real.pi/2 < C)
    (ha : 0 ≤ A) (he : 0 < ε) (U : ℝ) (i : Fin (n+1)) :
    ∀ᶠ a in l, ∀ b, L.Holo B M b → ∀ u, -B ≤ u → ∀ K ∈ Icc 2 U,
      SideSegment (L.phase a b i u) (L.sideRe a b i A K u) C (L.rate a b i u) ε := by
  have h := L.forward_smooth B M
  exact L.packets_iff.mp (h.side_segment hc (L.forward_controlled (h.width C i)) he ha U)

end Layout
end Hilbert16.Flags
