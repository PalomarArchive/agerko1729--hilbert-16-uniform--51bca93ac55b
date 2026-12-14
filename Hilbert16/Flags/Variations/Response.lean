module

public import Hilbert16.Flags.Variations.Sliding
public import Hilbert16.Flags.Variations.Column

@[expose] public section

/-! Response along a balanced real curve as a function of its actual
complex velocity. The error estimate uses the frozen holomorphic
differential and applies also to velocities of exponential growth. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit Layout Transfer
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α κ ι : Type} [Fintype ι] {f : Frame α} {m : Filter α} {n : ℕ}
    {d : E} {L : Layout f m n} {i : Fin (n+1)} {l : Filter (κ × E)} {U : κ × E → ℝ}
    {bg : Fin (n+1) → (ι → ℂ) → ℂ} {γ : κ → E → Point n (ι → ℂ)}
    {place : κ × E → ℂ} {H : Site L i (uncurry γ) place l} {y : ι → ℂ}
    {F : Point n (ι → ℂ) → ℂ} {S : RowFormula n (ι → ℂ)}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)

def response (L : Layout f m n) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
    (F : X → ℂ) (z : X) (v : Y) := ∑ k,v k * sense L bg (0,Pi.single k 1) F z

set_option maxHeartbeats 1000000 in
theorem Sliding.response (hg : Sliding L i bg l γ) (h : Active H bg y)
    (hs : samples L i (uncurry γ) place bg F S l) (hu : Tendsto U l atTop)
    (hp : H.masks.Surplus U) (hv : ExpBound l U (velocity γ d)) (a : ℝ) :
    Rate l U a (fun x => fderiv ℝ (F ∘ γ x.1) x.2 d - response L bg F (uncurry γ x) (velocity γ d x)) := by
  let C := fun x => liveMap L i bg S (uncurry γ x) - (frozenMap L i bg S (uncurry γ x)).restrictScalars ℝ
  let c : ℝ := 1+Fintype.card ι
  obtain ⟨b,_,hb⟩ := growth_rate hu hv
  have hc : Rate l U (a-b) C := h.curve_loss hs hp (a-b)
  have hk : Rate l U (a-b) (fun x => c*‖C x‖) := by
    simpa only [zero_add] using (Rate.const hu c).product hc (v:=fun x => c*‖C x‖)
      (.of_forall fun _ => by simp [norm_mul])
  rw [← sub_add_cancel a b]
  apply hk.product hb
  filter_upwards [hg.differential h hs] with x hx
  simp only [hx.2.1,Response.response,hx.2.2,Real.norm_of_nonneg (show 0 ≤ c*‖C x‖ by unfold c; positivity)]
  exact columns_gap (liveMap L i bg S (uncurry γ x)) (frozenMap L i bg S (uncurry γ x)) (velocity γ d x)

theorem Sliding.responds (hg : Sliding L i bg l γ) (h : Active H bg y)
    (hs : samples L i (uncurry γ) place bg F S l) (hu : Tendsto U l atTop)
    (hp : H.masks.Surplus U) (hc : CostsAtMost l H.masks.V U)
    (hv : ExpBound l U (velocity γ d)) {w : κ × E → Y}
    (he : ∀ a,Rate l U a (velocity γ d - w)) (a : ℝ) :
    Rate l U a (fun x => fderiv ℝ (F ∘ γ x.1) x.2 d - Response.response L bg F (uncurry γ x) (w x)) := by
  let r := fun x => Response.response L bg F (uncurry γ x)
  have hr : Rate l U a (fun x => r x (velocity γ d x) - r x (w x)) := by
    let A := liveMap L i bg S ∘ uncurry γ
    let c : ℝ := Fintype.card ι
    have hA : ExpBound l U A := hc.growth H.masks.large (h.curve_maps hs).1
    have hk : ExpBound l U (fun x => c*‖A x‖) := (ExpBound.const hu c).prod hA
      (.of_forall fun _ => by simp [norm_mul])
    obtain ⟨b,_,hb⟩ := growth_rate hu hk
    rw [← show b+(a-b)=a by ring]
    apply hb.product (he (a-b))
    filter_upwards [hg.differential h hs] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ c*‖A x‖ by unfold c; positivity)]
    have eq : r x (velocity γ d x) - r x (w x) = columns (A x) ((velocity γ d - w) x) := by
      simp only [r,Response.response,hx.2.2,columns,A,comp_apply,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    rw [eq];exact columns_bound ..
  apply ((hg.response h hs hu hp hv a).add hr hu).congr
  exact .of_forall fun _ => sub_add_sub_cancel _ _ _

end Hilbert16.Flags.Response
