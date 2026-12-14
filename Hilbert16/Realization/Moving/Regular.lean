module

public import Hilbert16.Realization.Moving.Costs

@[expose] public section

/-! Uniform and individual estimates. A single support carrying
a chosen cost at each point suffices on each individual test. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

open Expansion CauchyGreen

variable {r : ℝ}

def term (i : Fin (n+1)) (ε r : ℝ) (G : β × ℂ → ℂ) (x : β) : Term ℂ where
  support := {z | G (x,z) ≠ 0}
  cost z := Classical.epsilon (fun W => (T.D x).Allowed i ε z W ∧ ‖G (x,z)‖ ≤ Real.exp (-r*W))

lemma term_mem {z : ℂ} {x : β} (h : T.LocalCost i ε r (x,z) (G (x,z)))
    (hz : z ∈ (T.term i ε r G x).support) :
    (T.D x).Allowed i ε z ((T.term i ε r G x).cost z) ∧
      ‖G (x,z)‖ ≤ Real.exp (-r*(T.term i ε r G x).cost z) :=
  Classical.epsilon_spec (h.resolve_left hz)

lemma term_bound {z : ℂ} {x : β} (h : T.LocalCost i ε r (x,z) (G (x,z))) :
    ‖G (x,z)‖ ≤ (T.term i ε r G x).bound r z := by
  unfold Term.bound
  by_cases hz : z ∈ (T.term i ε r G x).support
  · rw [indicator_of_mem hz]
    exact (T.term_mem h hz).2
  rw [indicator_of_notMem hz,show G (x,z)=0 from not_ne_iff.mp hz,norm_zero]

structure Regular (i : Fin (n+1)) (k : ℕ) (O : β → Set ℂ) (G : β × ℂ → ℂ) : Prop where
  smooth : T.Smooth k O G
  growth : T.Growth i k O G
  costs : T.Costs i k O (delta G)

lemma sectors (k i) : T.points k (T.zone i) ≤ T.points k (T.sector i) :=
  T.points_le le_rfl ((T.here _ _).mono fun x hx => (T.D x.1).zone_sector _ hx.1)

lemma nonneg (k i) : ∀ᶠ x in T.points k (T.sector i), 0 ≤ (T.Z i x).re :=
  (T.here _ _).mono fun x hx => (T.D x.1).nonneg hx.1

lemma weight_hol (T : L.Moving m A B U p) (k i) (t : ℝ) :
    ∀ᶠ x in T.points k (T.sector i), AnalyticAt ℂ (sectionAt x.1 (weight (T.Z i) t)) x.2 :=
  (T.here _ _).mono fun x hx => ((T.D x.1).phase_hol t hx.1).cexp

lemma weight_growth (k i) (t : ℝ) : T.Growth i k (T.sector i) (weight (T.Z i) t) := by
  refine ⟨|t|,abs_nonneg _,0,le_rfl,?_⟩
  filter_upwards [T.here _ _] with x hx
  rw [add_zero]
  exact (T.D x.1).phase_bound t hx.1

lemma fixed {P : β × ℂ → Prop} (h : ∀ᶠ x in T.points k O, P x) :
    ∀ᶠ x in m, ∀ᶠ z in far (O x), P (x,z) :=
  (T.every.mp h).mono fun _ h => eventually_far.mpr ⟨_,h⟩

variable {T}

lemma Growth.restrict (hG : T.Growth i k O G) (hv : T.points h P ≤ T.points k O) : T.Growth i h P G :=
  let ⟨H,hH,K,hK,hG⟩ := hG
  ⟨H,hH,K,hK,hG.filter_mono hv⟩

lemma Growth.mul (hG : T.Growth i k O G) (hF : T.Growth i k O F) : T.Growth i k O (F*G) := by
  obtain ⟨H,hH,K,hK,hG⟩ := hG
  obtain ⟨J,hJ,M,hM,hF⟩ := hF
  refine ⟨J+H,by positivity,M+K,by positivity,?_⟩
  filter_upwards [hG,hF] with x hg hf
  rw [Pi.mul_apply,norm_mul]
  refine (mul_le_mul hf hg (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

lemma Growth.one (h : ∀ᶠ x in T.points k O, ‖G x‖ ≤ 1) : T.Growth i k O G :=
  ⟨0,le_rfl,0,le_rfl,by simpa using h⟩

lemma Regular.restrict (hg : T.Regular i k O G) (hv : T.points h P ≤ T.points k O) :
    T.Regular i h P G := ⟨hg.smooth.filter_mono hv,hg.growth.restrict hv,hg.costs.restrict hv⟩

lemma Regular.of_hol (hf : ∀ᶠ x in T.points k O, AnalyticAt ℂ (sectionAt x.1 G) x.2)
    (hg : T.Growth i k O G) : T.Regular i k O G :=
  ⟨hf.mono fun _ hz => (hz.restrictScalars (𝕜 := ℝ)).contDiffAt,hg,
    Costs.zero (hf.mono fun _ hz => dbar_eq_zero hz.differentiableAt)⟩

lemma Costs.fixed (h : T.Costs i k O G) :
    ∀ᶠ x in m, (T.D x).Listed i (O x) (sectionAt x G) := by
  obtain ⟨ε,he,r,hr,h⟩ := h
  filter_upwards [T.fixed h] with x hx
  let t := T.term i ε r G x
  refine ⟨ε,he,{t},?_,r,hr,?_⟩
  · filter_upwards [hx] with z hz u hu hh
    rw [Finset.mem_singleton] at hu
    subst u
    exact (T.term_mem hz hh).1
  filter_upwards [hx] with z hz
  rw [Gluing.envelope,Finset.sum_singleton]
  exact T.term_bound hz

lemma Regular.fixed (h : T.Regular i k O G) :
    ∀ᶠ x in m, (T.D x).Regular i (O x) (sectionAt x G) := by
  obtain ⟨C,hC,K,hK,hg⟩ := h.growth
  filter_upwards [T.fixed h.smooth,T.fixed hg,h.costs.fixed] with x hs hg hc
  exact ⟨hs,⟨C,hC,K,hK,hg⟩,hc⟩

variable [m.NeBot]

lemma Regular.estimate (h : T.Regular i k O G) : T.Estimate i k O G :=
  ⟨h.smooth,h.growth,h.costs.envelope⟩

lemma Regular.multiply (h : T.Regular i k O G)
    (hf : ∀ᶠ x in T.points k O, AnalyticAt ℂ (sectionAt x.1 F) x.2) (hb : T.Growth i k O F) :
    T.Regular i k O (F*G) := by
  refine ⟨?_,h.growth.mul hb,(h.costs.mul hb).congr ?_⟩
  · filter_upwards [hf,h.smooth] with x hf hg
    exact (hf.restrictScalars (𝕜 := ℝ)).contDiffAt.mul hg
  filter_upwards [hf,h.smooth] with x hf hg
  change F x * delta G x = dbar (fun z => sectionAt x.1 F z * sectionAt x.1 G z) x.2
  rw [dbar_mul (hf.differentiableAt.restrictScalars ℝ) (hg.differentiableAt one_ne_zero),
    dbar_eq_zero hf.differentiableAt,mul_zero,add_zero]
  rfl

lemma Costs.mul_log (hg : T.Costs i k O G) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ᶠ x in T.points k O, ‖F x‖ ≤ Real.exp (C*(1+(T.Z i x).re+T.val i x))) :
    T.Costs i k O (F*G) := by
  obtain ⟨ε,he,r,hr,hg⟩ := hg
  refine ⟨ε,he,r/2,half_pos hr,?_⟩
  filter_upwards [hg,hf,T.cost i k O he (half_pos hr) hc] with x hg hf ht
  rcases hg with hz | ⟨W,hW,hh⟩
  · exact .inl (by simp [hz])
  refine .inr ⟨W,hW,?_⟩
  rw [Pi.mul_apply,norm_mul]
  refine (mul_le_mul hf hh (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [(ht W hW).2.2.2]

lemma path_costs [Driven drift] (T : L.Moving m A B U p drift) (hj : j ≤ i) (k) :
    T.Costs i k (T.zone i) (fun x => dbar (L.path (T.a x.1) (T.b x.1) j) x.2) := by
  obtain ⟨x,_⟩ := (eventually_true (f := m)).exists
  have hr : drift.getD 1 ∈ Ioc (0:ℝ) 1 := ⟨Driven.pos (drift:=drift),((T.D x).motion i).damping.2⟩
  exact ⟨_,hr,_,hr.1,(T.here _ _).mono fun x hx => (T.D x.1).path_cost hj hx.1⟩

lemma weight_regular [Driven drift] (T : L.Moving m A B U p drift) (k i) (t : ℝ) :
    T.Regular i k (T.zone i) (weight (T.Z i) t) := by
  have hs := (T.here k (T.sector i)).filter_mono (T.sectors k i)
  refine ⟨hs.mono (fun x hx => (contDiffAt_const.mul ((T.D x.1).smooth hx.1).cexp).cexp),
    (T.weight_growth k i t).restrict (T.sectors k i),?_⟩
  let F := fun x => weight (T.Z i) t x * (t:ℂ) * T.Z i x
  have hb : ∀ᶠ x in T.points k (T.zone i), ‖F x‖ ≤ Real.exp ((|t|+1)*(1+(T.Z i x).re+T.val i x)) :=
    hs.mono fun x hx => (T.D x.1).gradient_bound t hx.1
  exact ((T.path_costs (le_refl i) k).mul_log (by positivity) hb).congr
    (hs.mono fun x hx => ((T.D x.1).weight_gradient t hx.1).symm)

lemma Regular.normalize [Driven drift] (h : T.Regular i k O G) (hs : T.points k O ≤ T.points k (T.zone i)) (t : ℝ) :
    T.Regular i k O (weight (T.Z i) t * G) := by
  have hf := (T.weight_regular k i t).restrict hs
  refine ⟨?_,h.growth.mul hf.growth,((h.costs.mul hf.growth).add (hf.costs.mul h.growth)).congr ?_⟩
  · filter_upwards [hf.smooth,h.smooth] with x hf hg using hf.mul hg
  filter_upwards [hf.smooth,h.smooth] with x hf hg
  exact (dbar_mul (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)).symm

end Hilbert16.Flags.Layout.Moving
