module

public import Hilbert16.Realization.Blend
public import Hilbert16.Realization.Support

@[expose] public section

/-! Ordinary estimates on the working domain of a realization.
These yield both kinds of targets needed in the isolation argument. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}

open CauchyGreen Expansion

variable {u t C : ℝ} {O V : Set ℂ} {G : ℂ → ℂ} {H : Level}

def Z (_D : L.TestPath a b A B U p drift) (i : Fin (n+1)) (z : ℂ) := Complex.exp (L.path a b i z)

def scale (_D : L.TestPath a b A B U p drift) (i : Fin (n+1)) (u : ℝ) := Real.exp (L.realPath a b i u)

def phase (i : Fin (n+1)) (t : ℝ) (z : ℂ) := (t:ℂ) * D.Z i z

lemma phase_re (i) (t z) : (D.phase i t z).re = t * L.reScale a b i z := by
  simp [phase,Z,reScale]

lemma phase_hol (D : L.TestPath a b A B U p) (t) (hz : z ∈ D.sector i) : AnalyticAt ℂ (D.phase i t) z :=
  analyticAt_const.mul (D.hol hz).cexp

lemma phase_bound (t) (hz : z ∈ D.sector i) :
    ‖Complex.exp (D.phase i t z)‖ ≤ Real.exp (|t| * L.reScale a b i z) := by
  rw [Complex.norm_exp,D.phase_re,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (D.nonneg hz)

lemma ray_sector (i) (hu : -B ≤ u) : (u:ℂ) ∈ D.sector i :=
  ⟨hu,by simp,by simp [D.ray i u hu]; positivity⟩

lemma ray_margin (i) (hu : -B ≤ u) : 1 ≤ D.margin i u := by
  rw [margin,cosine,D.ray i u hu,Complex.ofReal_im,Real.cos_zero,mul_one]
  exact (D.logRate i).fast hu

lemma scale_ray (i) (hu : -B ≤ u) : D.Z i u = D.scale i u := by
  simp only [Z,scale,D.ray i u hu,Complex.ofReal_exp]

lemma ray_bounds (i) (hu : -B ≤ u) :
    D.scale i u / 2 ≤ ((D.band i).L u).re ∧ ((D.band i).L u).re ≤ D.scale i u := by
  have h := D.strip i u (D.ray_sector i hu)
  have hs := D.scale_ray i hu
  change Complex.exp (L.path a b i u) = _ at hs
  rw [D.side]
  simpa only [hs,Complex.ofReal_re] using
    And.intro (h.lower p D.exponent (D.ray_margin i hu)) (h.upper p D.exponent)

lemma weight_ray (i) (t) (hu : -B ≤ u) :
    weight (D.Z i) t u = Real.exp (t * D.scale i u) := by
  rw [weight,D.scale_ray i hu,Complex.ofReal_exp,Complex.ofReal_mul]

def Growth (_D : L.TestPath a b A B U p drift) (i : Fin (n+1)) (O : Set ℂ) (G : ℂ → ℂ) :=
  ∃ C ≥ 0, ∃ K ≥ 0, ∀ᶠ z in far O, ‖G z‖ ≤ Real.exp (C * L.reScale a b i z + K)

structure Regular (i : Fin (n+1)) (O : Set ℂ) (G : ℂ → ℂ) : Prop where
  smooth : ∀ᶠ z in far O, ContDiffAt ℝ 1 G z
  growth : D.Growth i O G
  defects : D.Listed i O (dbar G)

lemma damped_iff {r : ℝ} {v : ℂ} : L.Damped a b A B U r i z v ↔
    v = 0 ∨ ∃ W, D.Allowed i r z W ∧ ‖v‖ ≤ Real.exp (-r*W) := by
  constructor
  · intro h
    cases h with
    | zero => exact .inl rfl
    | junction k hk hs hc hh => exact .inr ⟨_,.junction k hk hs hc,hh⟩
    | cutoff k j s hk hs hd ho hl hr hb hm hh => exact .inr ⟨_,.cutoff k j s hk hs hd ho hl hr hb hm,hh⟩
  rintro (rfl|⟨W,hw,hh⟩)
  · exact .zero
  cases hw with
  | junction k hk hs hc => exact .junction k hk hs hc hh
  | cutoff k j s hk hs hd ho hl hr hb hm => exact .cutoff k j s hk hs hd ho hl hr hb hm hh

lemma path_cost [Driven drift] (hj : j ≤ i) (hz : z ∈ D.zone i) : dbar (L.path a b j) z = 0 ∨
    ∃ W, D.Allowed i (drift.getD 1) z W ∧ ‖dbar (L.path a b j) z‖ ≤ Real.exp (-(drift.getD 1)*W) :=
  D.damped_iff.mp ((D.motion i).defect (Driven.pos (drift:=drift)) z hz j hj)

lemma path_listed [Driven drift] (i) : D.Listed i (D.zone i) (dbar (L.path a b i)) := by
  let F := dbar (L.path a b i)
  let r := drift.getD 1
  let t : Term ℂ := ⟨{z | F z ≠ 0},
    fun z => Classical.epsilon fun W => D.Allowed i r z W ∧ ‖F z‖ ≤ Real.exp (-r*W)⟩
  have h (z) (hz : z ∈ D.zone i) (hn : z ∈ t.support) :
      D.Allowed i r z (t.cost z) ∧ ‖F z‖ ≤ Real.exp (-r*t.cost z) :=
    Classical.epsilon_spec ((D.path_cost le_rfl hz).resolve_left hn)
  refine ⟨r,⟨Driven.pos (drift:=drift),(D.motion i).damping.2⟩,{t},?_,r,Driven.pos (drift:=drift),?_⟩
  · filter_upwards [far_mem _] with z hz u hu hm
    rw [Finset.mem_singleton] at hu
    subst u
    exact (h z hz hm).1
  filter_upwards [far_mem _] with z hz
  change ‖F z‖ ≤ _
  rw [Gluing.envelope,Finset.sum_singleton,Term.bound]
  by_cases hn : z ∈ t.support
  · rw [indicator_of_mem hn]; exact (h z hz hn).2
  rw [indicator_of_notMem hn,show F z = 0 from not_ne_iff.mp hn,norm_zero]

lemma weight_gradient (t : ℝ) (hz : z ∈ D.sector i) :
    dbar (weight (D.Z i) t) z = weight (D.Z i) t z * (t:ℂ) * D.Z i z * dbar (L.path a b i) z := by
  have h := (D.smooth hz).differentiableAt one_ne_zero
  have hc : DifferentiableAt ℝ (fun _ : ℂ => (t:ℂ)) z := differentiableAt_const _
  unfold weight Z
  have he : DifferentiableAt ℝ (fun w => (t:ℂ) * Complex.exp (L.path a b i w)) z := hc.mul h.cexp
  rw [dbar_exp he,dbar_mul hc h.cexp,dbar_exp h,dbar_eq_zero (differentiableAt_const _)]
  ring

lemma gradient_bound (t : ℝ) (hz : z ∈ D.sector i) :
    ‖weight (D.Z i) t z * (t:ℂ) * D.Z i z‖ ≤
      Real.exp ((|t|+1)*(1+L.reScale a b i z+L.realPath a b i z.re)) := by
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have ht : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
  have hw : ‖weight (D.Z i) t z‖ ≤ Real.exp (|t| * L.reScale a b i z) := D.phase_bound t hz
  have h₁ : ‖D.Z i z‖ ≤ Real.exp (L.realPath a b i z.re+1) := by
    rw [Z,Complex.norm_exp,Real.exp_le_exp]
    linarith [(abs_le.mp (D.strip i z hz).real_error).2]
  refine (mul_le_mul (mul_le_mul hw ht (abs_nonneg _) (Real.exp_pos _).le) h₁ (norm_nonneg _) (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have hh := (D.rates i _ hz.1).large
  linarith [D.nonneg hz,mul_nonneg (abs_nonneg t) (show 0 ≤ L.realPath a b i z.re by linarith)]

variable {D}

lemma Listed.mul_log {F : ℂ → ℂ} (h : D.Listed i O F) (hc : 0 ≤ C)
    (hb : ∀ᶠ z in far O, ‖G z‖ ≤ Real.exp (C*(1+L.reScale a b i z+L.realPath a b i z.re))) :
    D.Listed i O (G*F) := by
  obtain ⟨ε,he,S,hs,hf⟩ := h
  refine ⟨ε,he,S,hs,hf.mul ?_ (hs.grows he)⟩
  by_cases ht : i = Fin.last n
  · subst i
    exact fun t hT _ _ => ⟨0,eventually_inf_principal.mpr (hs.mono fun z hz hs => (hz _ hT hs).last.elim)⟩
  obtain ⟨j,hj,rfl⟩ := exists_prev ht
  obtain ⟨B',_,H⟩ := D.adjusted hj he
  obtain ⟨K,Q⟩ := D.request he.1 1
  exact (hs.list hj B').cofactor H Q hc fun _ _ => hb.filter_mono inf_le_left

lemma weight_regular [Driven drift] (D : L.TestPath a b A B U p drift) (i) (t : ℝ) :
    D.Regular i (D.zone i) (weight (D.Z i) t) := by
  have hs := (far_mem _).mono (D.zone_sector i)
  refine ⟨hs.mono (fun _ hz => (contDiffAt_const.mul (D.smooth hz).cexp).cexp),
    ⟨|t|,abs_nonneg _,0,le_rfl,hs.mono fun _ hz => by rw [add_zero]; exact D.phase_bound t hz⟩,?_⟩
  exact ((D.path_listed i).mul_log (by positivity) (hs.mono fun _ hz => D.gradient_bound t hz)).congr
    (hs.mono fun _ hz => (D.weight_gradient t hz).symm)

lemma Growth.restrict (h : D.Growth i O G) (hv : far V ≤ far O) : D.Growth i V G :=
  let ⟨C,hC,K,hK,h⟩ := h
  ⟨C,hC,K,hK,h.filter_mono hv⟩

lemma Regular.restrict (h : D.Regular i O G) (hv : far V ≤ far O) : D.Regular i V G :=
  ⟨h.smooth.filter_mono hv,h.growth.restrict hv,h.defects.restrict hv⟩

lemma Regular.of_hol (h : ∀ᶠ z in far O, AnalyticAt ℂ G z) (hg : D.Growth i O G) :
    D.Regular i O G :=
  ⟨h.mono fun _ hz => (hz.restrictScalars (𝕜 := ℝ)).contDiffAt,hg,
    Listed.zero (h.mono fun _ hz => dbar_eq_zero hz.differentiableAt)⟩

lemma Regular.normalize [Driven drift] (h : D.Regular i O G) (hs : far O ≤ far (D.zone i)) (t : ℝ) :
    D.Regular i O (weight (D.Z i) t * G) := by
  let F := weight (D.Z i) t
  have hh := (D.weight_regular i t).restrict hs
  have h₀ := ((far_mem _).mono (D.zone_sector i)).filter_mono hs
  have hw : ∀ᶠ z in far O, ‖F z‖ ≤ Real.exp (|t| * L.reScale a b i z) :=
    h₀.mono fun _ hz => D.phase_bound t hz
  obtain ⟨C,hc,K,hk,hg⟩ := h.growth
  have hb : ∀ᶠ z in far O, ‖G z‖ ≤ Real.exp ((C+K)*(1+L.reScale a b i z+L.realPath a b i z.re)) := by
    filter_upwards [h₀,hg] with z hz hg
    have hv : 0 ≤ L.realPath a b i z.re := le_trans (by norm_num) (D.rates i _ hz.1).large
    exact hg.trans (Real.exp_le_exp.mpr (by
      linarith [mul_nonneg hk (D.nonneg hz),mul_nonneg (add_nonneg hc hk) hv]))
  refine ⟨?_,⟨|t|+C,by positivity,K,hk,?_⟩,
    ((h.defects.mul (abs_nonneg t) hw).add (hh.defects.mul_log (add_nonneg hc hk) hb)).congr ?_⟩
  · filter_upwards [hh.smooth,h.smooth] with z ha hg using ha.mul hg
  · filter_upwards [hw,hg] with z hz hg
    rw [Pi.mul_apply,norm_mul,add_mul,add_assoc,Real.exp_add]
    exact mul_le_mul hz hg (norm_nonneg _) (Real.exp_pos _).le
  filter_upwards [hh.smooth,h.smooth] with z ha hg
  exact (dbar_mul (ha.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)).symm

theorem Regular.targets (h : D.Regular (prev i) (D.zone (prev i)) H.G)
    (hi : i ≠ 0) (hs : H.scale = D.scale (prev i)) : H.Targets (D.collarData i).collars := by
  obtain ⟨ε,he,S,hS,hcontrol⟩ := h.defects
  obtain ⟨B',hB,F⟩ := D.adjusted hi he
  obtain ⟨K,Q⟩ := D.request he.1 1
  let P := D.band (prev i)
  have hb : P.b ≤ -B' := by rw [D.left]; exact neg_le_neg hB
  let P' := P.cut (-B') hb
  have hw : P'.W ⊆ D.zone (prev i) := P.narrowed _ hb
  have hu := far_mono hw
  have hg : GlueBounds P' H S := by
    refine ⟨h.smooth.filter_mono hu,hcontrol.restrict hu,?_,?_⟩
    · obtain ⟨C,hc,Y,_,hy⟩ := h.growth.restrict hu
      change ∃ C ≥ 0, ∃ Y, ∀ᶠ z in far P'.W, ‖H.G z‖ ≤ Real.exp (C * (Complex.exp (P.f z)).re + Y)
      rw [D.log]
      exact ⟨C,hc,Y,hy⟩
    rw [hs]
    exact (eventually_ge_atTop (-B)).mono fun u hu => (D.ray_bounds _ hu).2
  obtain ⟨ψ,hψ⟩ := (D.motion i).wide
  exact F.targets Q he.1 le_rfl D.exponent (P := P') (D.log _) (D.side _)
    (fun z hz => ⟨hz.1,(D.zone_sector _ (hw hz)).2⟩)
    hψ ((hS.list hi B').mono hw) hg (D.collarData i)

end Hilbert16.Flags.Layout.TestPath
