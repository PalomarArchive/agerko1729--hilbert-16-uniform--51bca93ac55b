module

public import Hilbert16.Flags.Variations.Constraint
public import Hilbert16.Flags.ProfileProjection

@[expose] public section

/-! A projected trial velocity gives the derivative of every prepared
row, with an error of arbitrarily high exponential order. -/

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

open Spectrum
variable {T : GraphTangent n ι} {P : Profile n ι} {Z s : κ × E → ℂ}
local notation "W" => Complex.re ∘ Z

lemma velocity_prices (hz : Tendsto (W) l atTop)
    (he : ∀ j,(valueGrade hz).Priced (fun x => velocity γ d x j)) : ExpBound l (W) (velocity γ d) := by
  have hv (j) : ExpBound l (W) (fun x => velocity γ d x j) := by
    obtain ⟨a,ha⟩ := he j
    exact ⟨-(a-1),ha _ (sub_one_lt _)⟩
  obtain ⟨c,_,hc⟩ := ExpBound.common hz hv
  exact ⟨c,hc.mono fun _ hx => (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr hx⟩

structure Following (H : Site L i (uncurry γ) place l) (bg : Fin (n+1) → Y → ℂ)
    (y : Y) (Z s : κ × E → ℂ) (T : GraphTangent n ι) (d : E) : Prop where
  sliding : Sliding L i bg l γ
  active : Active H bg y
  large : Tendsto (Complex.re ∘ Z) l atTop
  surplus : H.masks.Surplus (Complex.re ∘ Z)
  cost : CostsAtMost l H.masks.V (Complex.re ∘ Z)
  growth : ExpBound l (Complex.re ∘ Z) (velocity γ d)
  projection : ∀ j,(fun x => velocity γ d x j)-s*T.velocities i.val (uncurry γ) j ∈ (valueGrade large).flat

theorem Sliding.follows (hg : Sliding L i bg l γ) (h : Active H bg y)
    (hz : Tendsto (W) l atTop) (hp : H.masks.Surplus (W)) (hc : CostsAtMost l H.masks.V (W))
    (hv : ExpBound l (W) (velocity γ d)) {u : Y}
    (hs : P.OnShell L bg i.val (uncurry γ) hz (fun j x => velocity γ d x j))
    (ho : ∀ᶠ x in l,velocity γ d x - s x • u ∈ P.offsets) :
    Following H bg y Z s (P.motion L bg u) d := by
  refine ⟨hg,h,hz,hp,hc,hv,?_⟩
  have he := hs.project (I:=Unit) (fun _ => s) (fun _ => u) (ho.mono fun x hx => by
    simp only [Fintype.sum_unique]
    exact hx)
  simpa only [Fintype.sum_unique] using he

variable (h : Following H bg y Z s T d) (hs : samples L i (uncurry γ) place bg F S l)
include h hs

theorem Following.smooth : ∀ᶠ x in l,DifferentiableAt ℝ (F ∘ γ x.1) x.2 :=
  (h.sliding.differential h.active hs).mono fun _ h => h.1

theorem Following.grows : ExpBound l (W) (F ∘ uncurry γ) :=
  h.cost.growth H.masks.large (h.active.curve_maps hs).2

theorem Following.slow (hc : CostsLess l H.masks.V (W)) : Rate l (W) 0 (F ∘ uncurry γ) :=
  hc.slow H.masks.large (h.active.curve_maps hs).2

theorem Following.defect (a : ℝ) :
    Rate l (W) a (fun x => fderiv ℝ (F ∘ γ x.1) x.2 d - s x*T.sense L bg (i.val+1) F (uncurry γ x)) := by
  let w := fun x j => s x*T.row i.val j (uncurry γ x)
  have hw (b : ℝ) : Rate l (W) b (velocity γ d-w) := by
    intro c hc
    filter_upwards [eventually_all.mpr fun j => h.projection j b c hc] with x hx
    exact (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr hx
  apply (h.sliding.responds h.active hs h.large h.surplus h.cost h.growth hw a).congr
  exact .of_forall fun x => by simp only [response,w,GraphTangent.sense,Finset.sum_apply,Pi.mul_apply,Finset.mul_sum,mul_assoc]

end Hilbert16.Flags.Response
