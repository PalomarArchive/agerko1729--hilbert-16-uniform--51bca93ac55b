module

public import Hilbert16.Flags.ExpansionOrder

@[expose] public section

/-! Uniqueness of the convergent arrays through any given lexicographic order. -/

noncomputable section
open Set Function Filter Metric Topology
open scoped Classical
namespace Hilbert16.Flags.Generated.Evaluation
variable {K E α : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E] {b : E} {n : ℕ}
  {χ : Character n α K} {l : Filter α} {U V : Array n K b} {f g : E → α → K}
  (u : Evaluation χ l U f) (v : Evaluation χ l V g)

def zero : Evaluation χ l (0 : Array n K b) 0 where
  coeff := 0
  analytic := .of_forall fun _ _ => analyticAt_const
  formal _ := rfl
  limits _ := .of_forall fun _ => ⟨0,.of_forall fun _ =>
    hasSum_zero.congr_fun (fun _ => by simp [lower]),by simpa using (tendsto_const_nhds (x := (0:K)) (f := l))⟩

def add : Evaluation χ l (U+V) (f+g) where
  coeff := u.coeff + v.coeff
  analytic := (u.analytic.and v.analytic).mono fun _ h a => (h.1 a).add (h.2 a)
  formal a := by
    rw [Series.coeff_add,← u.formal,← v.formal]
    rfl
  limits a := by
    filter_upwards [u.limits a,v.limits a] with y hu hv
    obtain ⟨L,hL,hf⟩ := hu
    obtain ⟨M,hM,hg⟩ := hv
    refine ⟨L+M,?_,?_⟩
    · filter_upwards [hL,hM] with t ht hu
      refine (ht.add hu).congr_fun fun e => ?_
      by_cases h : e < a <;> simp [lower,h,mul_add]
    refine (hf.add hg).congr' (.of_forall fun _ => ?_)
    simp only [Pi.add_apply]
    ring

theorem sum {ι : Type*} (s : Finset ι) {S : ι → Array n K b} {F : ι → E → α → K}
    (h : ∀ i ∈ s, Nonempty (Evaluation χ l (S i) (F i))) :
    Nonempty (Evaluation χ l (∑ i ∈ s, S i) (∑ i ∈ s, F i)) := by
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (show Nonempty (Evaluation χ l (0 : Array n K b) 0) from ⟨zero⟩)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    obtain ⟨u⟩ := h i (by simp)
    obtain ⟨v⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ⟨u.add v⟩

variable [NormedSpace ℝ E] [l.NeBot]

omit [l.NeBot] in
theorem common : ∀ᶠ y in 𝓝 b, ∀ a, U.coeff a = V.coeff a → u.coeff a y = v.coeff a y := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (u.analytic.and v.analytic)
  filter_upwards [ball_mem_nhds b hr] with y hy a he
  have hu : AnalyticOnNhd K (u.coeff a) (ball b r) := fun _ hz => (h hz).1 a
  have hv : AnalyticOnNhd K (v.coeff a) (ball b r) := fun _ hz => (h hz).2 a
  rw [← u.formal,← v.formal,AnalyticGerm.of_eq] at he
  exact hu.eqOn_of_preconnected_of_eventuallyEq hv (convex_ball _ _).isPreconnected
    (mem_ball_self hr) he hy

include u v

theorem equal_coeff {a : Exponent n} (h : ∀ e, e < a → U.coeff e = V.coeff e)
    (hs : ∀ᶠ y in 𝓝 b, Tendsto (fun t => χ (.ofAdd (-a)) t * (f y t - g y t)) l (𝓝 0)) :
    U.coeff a = V.coeff a := by
  rw [← u.formal,← v.formal,AnalyticGerm.of_eq]
  filter_upwards [u.common v, u.limits a, v.limits a,hs] with y he hu hv ht
  obtain ⟨L,hL,hf⟩ := hu
  obtain ⟨M,hM,hg⟩ := hv
  have hl : L =ᶠ[l] M := by
    filter_upwards [hL,hM] with t hu hv
    refine (hu.congr_fun fun e => ?_).unique hv
    by_cases ha : e < a
    · simp [lower,ha,he e (h e ha)]
    simp [lower,ha]
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique ((hf.sub hg).congr' ?_) ht
  filter_upwards [hl] with t ht'
  rw [ht']
  ring

theorem through (a : Exponent n)
    (h : ∀ e, e ≤ a → ∀ᶠ y in 𝓝 b, Tendsto (fun t => χ (.ofAdd (-e)) t * (f y t - g y t)) l (𝓝 0)) :
    U.coeff a = V.coeff a := by
  by_contra hn
  have he : (U-V).coeff a ≠ 0 := by rwa [Series.coeff_sub,ne_eq,sub_eq_zero]
  have hd : U - V ≠ 0 := fun h => he (by rw [h]; rfl)
  obtain ⟨d,hh,hl⟩ := Series.exists_leading hd
  have hle : d ≤ a := le_of_not_gt fun h => he (hl a h)
  have hz : ∀ e, e < d → U.coeff e = V.coeff e := by
    intro e he
    simpa only [Series.coeff_sub,sub_eq_zero] using hl e he
  exact hh (by simp [u.equal_coeff v hz (h d hle)])

theorem unique (h : ∀ᶠ y in 𝓝 b, f y =ᶠ[l] g y) : U = V := by
  refine Series.ext fun a => u.through v a fun e _ => ?_
  filter_upwards [h] with y he
  exact tendsto_const_nhds.congr' (he.mono fun _ ht => by simp [ht])

end Hilbert16.Flags.Generated.Evaluation
