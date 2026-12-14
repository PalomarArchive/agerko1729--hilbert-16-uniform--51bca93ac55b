module

public import Hilbert16.Flags.Intrinsic.RawSymmetry
public import Hilbert16.Flags.Intrinsic.ColumnDomain
public import Hilbert16.Flags.Variations.MirrorProfile

@[expose] public section

/-! Conjugation at the terminal ordinary projection. Only
the all-zero coefficient enters the terminal equations. -/

noncomputable section
open Function Filter Set Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {D : Tree n (ι→ℂ) (n+1)}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "b" => P.ordinary L bg

def TipSymmetry (P : Profile n ι) := P.Each fun _ _ F => ∀ w,F.centerValue (star w)=conj (F.centerValue w)

omit [Fintype ι] in
lemma TipSymmetry.pilot (h : P.TipSymmetry) (hD : D.Clean) (v : Y) : (P.step v D.pilot).TipSymmetry := by
  refine ⟨h,fun w => ?_⟩
  rw [Tree.pilot,hD.reflectMix_value]
  simp [map_ofNat,add_comm]

lemma TipSymmetry.reflect (h : P.TipSymmetry) (ho : P.OrdinaryReady (lift y))
    {u w : X} (he : w.2=star u.2) (hs : P.solves 0 u) : P.solves 0 w := by
  induction P with
  | empty => trivial
  | step P v D ih =>
    refine ⟨ih h.1 ho.1 hs.1,?_⟩
    have ht := hs.2
    rw [zero_branch_eq ho.2.1] at ht ⊢
    rw [he,h.2,ht,map_zero]

theorem TipSymmetry.ordinary (h : P.TipSymmetry) (ho : P.OrdinaryReady (lift y)) (hr : P.Reflects y) :
    ∀ᶠ z in 𝓝 (lift y),b (star z)=star (b z) := by
  have hh : star (lift y)=lift y := funext fun _ => Complex.conj_ofReal _
  have ht : Tendsto star (𝓝 (lift y)) (𝓝 (lift y)) := by
    simpa only [hh] using continuous_star.tendsto (lift y)
  have hu : Tendsto b (𝓝 (lift y)) (𝓝 (lift y)) := by
    simpa only [ho.value] using (ho.analytic (L:=L) (bg:=bg)).continuousAt.tendsto
  have hv := (ho.section (L:=L) (bg:=bg) (x:=(0,lift y))).1.graph
  filter_upwards [ho.near (L:=L) (bg:=bg),
    ((tendsto_const_nhds.prodMk_nhds ht |>.prodMk_nhds (ht.comp hu)).eventually hv)] with z hz he
  refine (he.mp ⟨?_,h.reflect ho (u:=point L bg (0,z) (b z)) rfl hz.2⟩).symm
  change star (b z)-star z ∈ P.offsets
  rw [← star_sub];exact hr.offsets hz.1

end Hilbert16.Flags.Layout.Profile
