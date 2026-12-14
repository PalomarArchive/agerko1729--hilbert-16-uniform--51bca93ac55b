module

public import Hilbert16.Realization.Moving.Branch
public import Hilbert16.Realization.Moving.Lateral
public import Hilbert16.Expansion.Normalization

@[expose] public section

/-! Prescribe the finite supports of one left-clear leaf before
choosing the backstep. The total number of shifts depends only
on their cardinalities. Earlier zero subtrees can use arbitrary
and path-dependent budgets. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

open Expansion

variable {Y : Type} [Zero Y] (R : β → TestPath.Bands Y) {t M : ℝ} {I : Finset ℝ} {w : List ℝ}

variable (μ : Fin (n+1) → ℝ) (c c' : ℂ)

/-- Lateral limits on small fixed collars. Ordinary variables
may vary provided they approach the chosen ordinary target. -/
def Lateral (G : β × ℂ → ℂ) (σ : ℝ) (c : ℂ) :=
  ∀ᶠ ε in 𝓝[>] 0, Tendsto G (T.half 0 (T.collar 0 ε) 0 σ) (𝓝 c)

inductive Leaf : Fin (n+1) → List ℝ → ℕ → Prop
  | terminal (w : List ℝ) (I : Finset ℝ) (hb : T.Budget R 0 w (μ 0) I)
      (left : T.Lateral (child R w (μ 0)) 1 c) (right : T.Lateral (child R w (μ 0)) (-1) c') :
      Leaf 0 w (3*I.card+1)
  | step (i : Fin (n+1)) (w : List ℝ) (I : Finset ℝ) (hi : i ≠ 0) (hb : T.Budget R i w (μ i) I) (d)
      (tail : Leaf (prev i) (w ++ [μ i]) d) : Leaf i w (3*I.card+1+d)

def factors (i : Fin (n+1)) (x : β × ℂ) :=
  ∏ j ∈ Finset.Iic i, weight (T.Z j) (μ j) x

lemma factors_zero : T.factors μ 0 = weight (T.Z 0) (μ 0) := by
  have h : Finset.Iic (0 : Fin (n+1)) = {0} := by ext; simp
  ext x
  simp [factors,h]

lemma factors_next (hi : i ≠ 0) :
    T.factors μ i = T.factors μ (prev i) * weight (T.Z i) (μ i) := by
  have h : Finset.Iic i = insert i (Finset.Iic (prev i)) := by
    ext z
    simp only [Finset.mem_Iic,Finset.mem_insert]
    exact ⟨fun h => h.eq_or_lt.imp_right le_prev,fun h => h.elim Eq.le (fun hz => hz.trans (prev_lt hi).le)⟩
  have hn : i ∉ Finset.Iic (prev i) := by simp [(prev_lt hi).not_ge]
  ext x
  simp only [factors,h,Finset.prod_insert hn,Pi.mul_apply]
  rw [mul_comm]

lemma cores (i k) (he : ε ∈ Ioc (0:ℝ) 1) : T.points k (T.core i 1) ≤ T.points k (T.core i ε) := by
  refine T.points_le le_rfl ?_
  filter_upwards [T.here _ _] with x hx
  obtain ⟨hs,hm⟩ := ((T.D x.1).core_iff ⟨one_pos,le_rfl⟩).mp hx.1
  exact ((T.D x.1).core_iff he).mpr ⟨hs,he.2.trans hm⟩

lemma inner (hi : i ≠ 0) (k) : T.points k (T.core i 1) ≤ T.points k (T.core (prev i) 1) := by
  refine T.points_le le_rfl ?_
  filter_upwards [T.here _ _] with x hx
  exact (T.D x.1).core_nested (prev_lt hi) ((T.D x.1).core_sector _ ⟨one_pos,le_rfl⟩ hx.1)

lemma transfer_edge (he : ε ∈ Ioc (0:ℝ) 1) (hs : Decays (T.points k (T.collar i ε)) (T.V i) (G-F))
    (σ : ℝ) (h : Tendsto F (T.half 0 (T.collar i ε) i σ) (𝓝 c)) :
    Tendsto G (T.half k (T.edge i ε) i σ) (𝓝 c) := by
  have ha := T.edge_collar k i he
  have ht : T.half k (T.edge i ε) i σ ≤ T.points k (T.collar i ε) := inf_le_left.trans ha
  have hu : T.half k (T.edge i ε) i σ ≤ T.half 0 (T.collar i ε) i σ :=
    inf_le_inf_right _ (ha.trans (T.later (Nat.zero_le k)))
  have hv := (hs.tendsto (T.v_large _ _ _)).mono_left ht
  simpa only [Pi.sub_apply,sub_add_cancel,zero_add] using hv.add (h.mono_left hu)

variable {T R μ c c'} [m.NeBot] {d : ℕ}

theorem Leaf.normalized [Driven drift] (hl : T.Leaf R μ c c' i w d) (h : T.Expands R) (hg : T.Passable R i k w G) :
    c = c' ∧ Tendsto (T.factors μ i * G) (T.points (k+d) (T.core i 1)) (𝓝 c) := by
  induction hl generalizing k G with
  | terminal w I hb hc hc' =>
    let s := k+3*I.card
    have hh := hg.later (show k ≤ s by unfold s; omega)
    have hi := hh.isolation (hg.isolate hb h)
    obtain ⟨ε,he,hi,h₁,h₂⟩ := ((TestPath.small_parameters one_pos).and (hi.and (hc.and hc'))).exists
    have hm := (hh.normalize he (μ 0)).estimate.limit he (T.transfer_edge c he hi 1 h₁)
      (T.transfer_edge c' he hi (-1) h₂)
    rw [T.factors_zero,← Nat.add_assoc]
    exact ⟨hm.1,hm.2.mono_left (T.cores 0 (s+1) he)⟩
  | step i w I hi hb d ht ih =>
    let s := k+3*I.card
    have hh := hg.later (show k ≤ s by unfold s; omega)
    obtain ⟨ε,he,hg'⟩ := hh.advance hi hb hb.mem (hg.isolate hb h)
    obtain ⟨h₁,h₂⟩ := ih hg'
    have hs : k+(3*I.card+1+d)=s+1+d := by unfold s; omega
    rw [hs,T.factors_next μ hi,mul_assoc]
    refine ⟨h₁,(h₂.mono_left (T.inner hi _)).congr' ?_⟩
    filter_upwards [T.here _ _] with x hx
    have hB : T.blend i ε x = 1 := ((T.D x.1).blend_unit he ((T.back _ _).trans_le hx.2) hx.1).eq_of_nhds
    simp only [Pi.mul_apply,T.patch_inner hB]

theorem Leaf.limit [Driven drift] (hl : T.Leaf R μ c c' (Fin.last n) [] d) (h : T.Expands R)
    (hv : ∀ᶠ x in m, (R x).admissible []) (hg : T.Regular (Fin.last n) 0 (T.zone (Fin.last n)) (raw R []))
    (u : β → ℝ) (hu : ∀ᶠ x in m, T.stage d x ≤ u x) :
    c = c' ∧ Tendsto (fun x => T.factors μ (Fin.last n) (x,u x) * (R x).band [] (u x)) m (𝓝 c) := by
  have hb : T.Passable R (Fin.last n) 0 [] (raw R []) :=
    ⟨by simp,hv,hg,Eventually.of_forall fun _ _ _ _ => rfl⟩
  obtain ⟨h₁,h₂⟩ := hl.normalized h hb
  rw [zero_add] at h₂
  have ht := T.ray_half d (Fin.last n) 1 ⟨one_pos,le_rfl⟩ u hu
  exact ⟨h₁,h₂.comp (ht.mono_right inf_le_left)⟩

end Hilbert16.Flags.Layout.Moving
