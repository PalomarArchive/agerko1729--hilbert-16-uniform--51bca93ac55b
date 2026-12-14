module

public import Hilbert16.Interior.BridgeAnnulus
public import Hilbert16.Interior.BridgeCone

@[expose] public section

/-! # All six rules in the independent expression class -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac
variable {P Q X Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {T : Set Atom} {m n : ℕ}

def WrittenEntry (T : Set Atom) (L : Entry P) :=
  ∀ (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (S : Slots L.input.X Z) (b : Bool), Written T (L.rule Z S b)

theorem coeff_frame {D : Frame P} {g : P → X} {U : Set (X × Plane)} {f : X × Plane → Q}
    (hg : Formula (Prod.fst '' D.region.U) g) (hf : Formula U f)
    (hv : ∀ w ∈ D.base.U, (g w.1,(D.times w).2) ∈ U) :
    Formula (D.times '' D.base.U) (fun w => f (g w.1,w.2)) := by
  have hi : MapsTo Prod.fst (D.times '' D.base.U) (Prod.fst '' D.region.U) := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨_,((D.mem_pair _).mp hw.1).1,rfl⟩
  refine hf.comp ((hg.comp Code.first hi).pair Code.second) ?_
  rintro _ ⟨w,hw,rfl⟩
  exact hv _ hw

variable {B : Box Q n} {O : Domain Q} {K : Set Q} {ρ R : ℝ}

def boxAtoms (T : Set Atom) (A : B.Kit O K ρ R) :=
  ∀ b, Code T (A.domain b).U (endpoint (B.model b).field)

theorem small (L : Box.Label P Q n) (hd : Framed L.D) (hg : Formula (Prod.fst '' L.D.region.U) L.g)
    (ho : Margins L.O) (hf : boxAtoms T L.A) : WrittenEntry T (.small L) := by
  intro Z _ _ _ S b
  exact (hd.graph (L.rule b) S (ho.box _ _) (coeff_frame hg (box_coeff _ _) (fun _ _ => mem_univ _))
    (hf b)).anchored.written

variable {D : Frame P} (g : P →L[ℝ] Box.Params Q n)

theorem box (A : B.Kit O K ρ R) (hd : Framed D) (ho : Margins O) (hf : boxAtoms T A) :
    WrittenEntry T (.box A D g) := by
  intro Z _ _ _ S b
  exact (hd.graph (A.rule D g b) S (ho.box _ _)
    (coeff_frame (.linear g) (box_coeff _ _) (fun _ _ => mem_univ _)) (hf b)).written

theorem root {B : Damped Q n} (A : B.Kit O K ρ R) {J : Domain Plane}
    (hd : Framed D) (ho : Margins O) (hj : Margins J) (hf : Code T (A.domain J).U (endpoint B.F)) :
    WrittenEntry T (.root A J D g) := by
  intro Z _ _ _ S b
  exact (hd.graph (A.rule J D g) S (ho.root _ hj)
    (coeff_frame (.linear g) (root_coeff _) (fun _ _ => mem_univ _)) hf).written

theorem large (A : Additive.Kit B O K ρ R) (up : Bool) (hd : Framed D) (ho : Margins O)
    (hf : Code T A.domain.U (endpoint ((Additive.kernel B.layers up).field B.f))) :
    WrittenEntry T (.large A D up g) := by
  intro Z _ _ _ S b
  exact ((hd.secure up g).graph (A.rule D up g) S (ho.inputBox _ _ _ _)
    (coeff_frame (.linear g) (additive_coeff _ _) (fun _ hw => Additive.valid_ends D up g hw)) hf).written

theorem two (L : TwoClock.Label P Q m n) (hd : Framed L.D) (hg : Formula (Prod.fst '' L.D.region.U) L.g)
    (ho : Margins L.O) (hf : Code T L.rule.dom.U (endpoint L.rule.F)) : WrittenEntry T (.two L) := by
  intro Z _ _ _ S b
  exact (hd.graph L.rule S (ho.cone _ _ _) (coeff_frame hg (cone_coeff _) (fun _ _ => mem_univ _)) hf).anchored.written

theorem annulus (L : Additive.Annulus.Label P Q m n) (hd : Framed L.D) (hg : Formula (Prod.fst '' L.D.region.U) L.g)
    (ho : Margins L.O) (hf : Code T L.rule.dom.U (endpoint L.rule.F)) : WrittenEntry T (.annulus L) := by
  intro Z _ _ _ S b
  exact (hd.graph L.rule S (ho.annulus _) (coeff_frame hg (annulus_coeff _ _ _) (fun _ hw => L.ready hw)) hf).anchored.written

end Hilbert16.Interior.Bridge

