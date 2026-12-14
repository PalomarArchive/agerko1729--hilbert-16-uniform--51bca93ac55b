module

public import Hilbert16.Transfer.Matched.Costs

@[expose] public section

/-! Error to arbitrary fixed charge for the annular transfer. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour.Approach
open Transfer.Sector.Annulus (Grid)
open Added
variable {m n : ℕ} {S : Profile m} {E : Profile n} {β : Amplitudes n}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {U : Added.Assigned S E β}
  {f : Phase (P × Amps m) (Amps n) → ℂ} {R : ℝ}
  {C : ℝ}
variable {α : Type*} {l : Filter α} {Y κ : α → ℝ} {x : α → Input (P × Amps m) n} {e : α → Bool} {a : α → ℂ}
  {γ : ℝ} (A : Approach l Y κ (fun i => (x i).2.2) γ) {F : Added.Source U p f}
include A

lemma priceH (F : Added.Source U p f) (j : ℕ) (d : ℝ) : Saves l Y d (fun i => price F j (κ i)) :=
  (A.err (F.scene.rows true j) d).scale _

lemma windowH (F : Added.Source U p f) (k : ℕ) :
    ∀ᶠ i in l,(∀ j≤k,8 ≤ (F.scene.rows true j).pitch*κ i) ∧ (∀ j≤k,price F j (κ i) ≤ 1/200) := by
  have hh : ∀ᶠ i in l,∀ j∈Finset.Iic k,8 ≤ (F.scene.rows true j).pitch*κ i ∧ price F j (κ i) ≤ 1/200 :=
    (eventually_all_finset _).mpr fun j _ => (A.order _).and
      (((A.priceH F j 1).zero one_pos).eventually_le_const (by norm_num))
  exact hh.mono (fun i hi => ⟨fun j hj => (hi j (Finset.mem_Iic.mpr hj)).1,fun j hj => (hi j (Finset.mem_Iic.mpr hj)).2⟩)

theorem annulus (hr : R ≤ F.D.r/8) (ht : ∀ᶠ i in l, Added.Regular F (e i) C R (κ i) (x i))
    (hb : ∀ᶠ i in l, (H C S E β f R).Safe (x i,a i) ∧ ‖a i‖ ≤ R) (k : ℕ) :
    Saves l Y ((k+1)*(U.G.s*γ)) (fun i => ‖(H C S E β f R).finish (x i,a i)-mtrH F (e i) (κ i) (x i) (a i) k‖) := by
  let d := (k+1)*(U.G.s*γ)
  have hs : 0 < U.G.s*γ := mul_pos U.G.pos A.pos
  have hu := ht.mono fun _ hi => hi.track
  have hp : Saves l Y d (fun i => total F k (κ i)) := Saves.sum _ (fun j _ => A.priceH F j d)
  have hf := A.factorH U.G hu
  have he := (((A.driftH F hu k).add (hp.scale 2)).scale 2).add
    ((hf.pow k).scale ((1/2)*Transfer.Sector.LogCircle.Series.size k (10*(ceiling F k+1))))
  refine (he.scale F.D.r).mono ?_
  filter_upwards [ht,hb,A.windowH F k,(hf.zero hs).eventually_le_const zero_lt_one,
    ((hf.scale (k*(ceiling F k+1))).zero hs).eventually_le_const (by norm_num : (0:ℝ)<1/100)]
    with i h₁ h₂ h₃ h₄ h₅
  exact ⟨norm_nonneg _,h₁.matched h₂.1 h₂.2 hr k h₃.1 h₃.2 h₄ h₅⟩

end Hilbert16.Interior.Contour.Approach

