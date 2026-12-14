module

public import Hilbert16.Transfer.Root.Projection

@[expose] public section

/-! Readout of the two factors in the endpoint relation. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Law
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
  {L : Law I} {ε μ κ : ℝ}
namespace Scene
variable (H : Scene L J b ε μ) (k : Role) (out : Bool) (p : Twig I)
  {y : Y} {v : Args Y}


variable {out}

theorem pick_value (ho : out=false → w=q) (hw : w ∈ (half σ b).region)
    (hv : args out L.s y q Q w z ∈ box J) :
    H.pick .value out σ κ y q Q w z = (H.site σ y q Q).U κ w z :=
  (H.pick_sum .value ho hw hv).tsum_eq.symm

private lemma picked (hk : k ≠ .value) (ho : out=false → w=q) (hw : w ∈ (half σ b).region)
    (hv : args out L.s y q Q w 0 ∈ box J) :
    HasSum (fun v : I × Twig I => cut κ (L.level (.force v.1 v.2)).1
      (atom (H.site σ y q Q) k (.force v.1 v.2) w 0))
      (H.pick k out σ κ y q Q w 0) := by
  let e : I × Twig I → Twig I := fun v => .force v.1 v.2
  have hi : Injective e := by
    rintro ⟨_,_⟩ ⟨_,_⟩ h
    injection h with h₁ h₂
    exact Prod.ext h₁ h₂
  let f := fun p => cut κ (L.level p).1 (atom (H.site σ y q Q) k p w 0)
  have hs : HasSum f _ := H.pick_sum k ho hw hv
  have hr : Function.support f ⊆ range e := by
    intro p hp
    cases p with
    | force i p => exact ⟨(i,p),rfl⟩
    | seed | alter | branch =>
      cases k <;> simp [f,cut,atom,Role.K,blank] at hk hp
  have ht := (hi.tsum_eq hr).trans hs.tsum_eq
  exact ht ▸ (hs.summable.comp_injective hi).hasSum

def drift (out σ : Bool) (κ : ℝ) (y : Y) (q Q w : ℂ) :=
  H.pick .integral out σ κ y q Q w 0 +
    H.pick .log false σ κ y q Q q 0 * (Complex.log w - Complex.log q)

theorem drift_eq (ho : out=false → w=q) (hw : w ∈ (half σ b).region)
    (hq : q ∈ (half σ b).region)
    (hv : args out L.s y q Q w 0 ∈ box J) (hx : args false L.s y q Q q 0 ∈ box J) :
    H.drift out σ κ y q Q w = (H.site σ y q Q).S κ w := by
  let A := H.site σ y q Q
  have hi := H.picked (κ:=κ) .integral (by decide) ho hw hv
  have hr := H.picked (κ:=κ) .log (by decide) (fun _ => rfl) hq hx
  have hs : HasSum (fun v => A.termS κ v w) (H.drift out σ κ y q Q w) := by
    refine (hi.add (hr.mul_right (Complex.log w - Complex.log q))).congr_fun ?_
    intro v
    simp only [atom,reduceCtorEq,↓reduceIte,mul_one]
    change cut κ (A.N (.force v.1 v.2)) (A.primitive v w) = cut κ (A.N (.force v.1 v.2)) (A.integral v w) + cut κ (A.N (.force v.1 v.2)) (A.residue v) * A.log w
    unfold cut Site.primitive
    ring
  exact hs.tsum_eq.symm

end Scene
end Hilbert16.Transfer.Sector.Root
