module

public import Hilbert16.Flags.Intrinsic.MaskTuple

@[expose] public section

/-! Joint holomorphic operations at compact sets of sight values. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι I : Type} [Fintype ι] [Fintype I] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}

namespace Sight
variable {P : L.Sight bg y i} {F : Point n (ι→ℂ) → I → ℂ} {g : (I→ℂ) → ℂ} {S : Set (I→ℂ)}

def InsideTuple (P : L.Sight bg y i) (F : Point n (ι→ℂ) → I → ℂ) (S : Set (I→ℂ)) :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ K ⊆ S,IsCompact K ∧ ∀ᶠ z in P.region δ,F (P.point z) ∈ K

lemma inside_box {m : Filter β} {w : β → I → ℂ} {D : I → Set ℂ}
    (h : ∀ j,∃ K ⊆ D j,IsCompact K ∧ ∀ᶠ z in m,w z j ∈ K) :
    ∃ K ⊆ Set.pi univ D,IsCompact K ∧ ∀ᶠ z in m,w z ∈ K := by
  choose K hs ha ht using h
  exact ⟨Set.pi univ K,fun _ h j _ => hs j (h j trivial),isCompact_univ_pi ha,
    (eventually_all.mpr ht).mono fun _ h j _ => h j⟩

lemma Inside.tuple {D : I → Set ℂ} (h : ∀ j,P.Inside (fun x => F x j) (D j)) :
    P.InsideTuple F (Set.pi univ D) :=
  (eventually_all.mpr h).mono fun _ ht => inside_box ht

theorem Tests.operate_tuple (h : ∀ j,P.Tests (fun x => F x j)) (hc : P.InsideTuple F S) (hg : AnalyticOnNhd ℂ g S) :
    P.Tests (g ∘ F) := by
  filter_upwards [P.site,eventually_all.mpr h,hc] with δ h hh ht
  obtain ⟨H,hH⟩ := h
  choose R hs using hh
  obtain ⟨K,hK,ha,ht⟩ := ht
  let A := fun w j => (R j).live w
  let B := fun x w j => (R j).frozen x w
  have hR := eventually_all.mpr fun j => (H.equivalent.mp (hs j)).2
  have hF : H.masks.Formula (lowerPoint i ∘ P.point) (fun _ => A) (fun x => B (P.point x)) :=
    Masks.Formula.pi fun j => (H.equivalent.mp (hs j)).1
  let z := Reexpansion.read (fun _ => A) (lowerPoint i ∘ P.point)
  have hv : ∀ᶠ t in P.region δ,z t ∈ K := by
    filter_upwards [hH.exacts,hR,ht] with x hx hr ht
    have he : F (P.point x) = z x := funext fun j => (hr j).self_of_nhds _ hx rfl
    rwa [he] at ht
  have he : ∀ᶠ x in P.region δ,AnalyticAt ℂ g (z x) := hv.mono fun _ h => hg _ (hK h)
  have hG : H.masks.Formula z (fun _ => g) (fun _ => g) := by
    refine .pure (fun k => ⟨he.mono fun _ he => he.restrictScalars.contDiffAt,fun j _ => ?_⟩) he
    have hC : ContinuousOn (iteratedFDeriv ℝ j g) K := fun a h =>
      (((hg a (hK h)).restrictScalars.contDiffAt (n:=j)).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
    obtain ⟨C,hC⟩ := ha.exists_bound_of_continuousOn hC
    exact ExpBound.bounded H.masks.large (hv.mono fun _ h => hC _ h)
  let V : RowFormula n (ι→ℂ) := ⟨g ∘ A,fun a => g ∘ B a⟩
  refine ⟨V,H.restore (S:=V) (hG.comp hF) ?_⟩
  filter_upwards [hR] with x hx
  filter_upwards [eventually_all.mpr hx] with t ht a ha hy
  exact congrArg g (funext fun j => ht j a ha hy)

end Sight
end Hilbert16.Flags.Layout
