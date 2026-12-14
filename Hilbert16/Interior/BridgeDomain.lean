module

public import Hilbert16.Interior.BridgeArithmetic

@[expose] public section

/-! # Released inequalities for admissible domains -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

abbrev Formula (U : Set X) (f : X → Y) := Code ∅ U f
def Margins (D : Domain X) := ∀ i, Formula D.U (D.g i)

namespace Margins
variable {D : Domain X} {E : Domain Y}

theorem whole : Margins (Domain.whole : Domain X) := fun i => Fin.elim0 i

theorem pull (h : Margins E) {v : X → Y} (hf : Formula univ v) {ha : ∀ x, AnalyticAt ℝ v x} :
    Margins (E.pull v ha) := fun i => (h i).comp (hf.mono (subset_univ _)) (fun _ hx => hx)

theorem restrict (h : Margins D) {v : X → ℝ} (hf : Formula D.U v) {ha : AnalyticOnNhd ℝ v D.U} :
    Margins (D.restrict v ha) :=
  Fin.cases (hf.mono inter_subset_left) (fun i => (h i).mono inter_subset_left)

theorem all {ι : Type} [Fintype ι] {D : ι → Domain X} (h : ∀ i, Margins (D i)) :
    Margins (Domain.all D) := by
  classical
  intro i
  let j := (Fintype.equivFin (Σ i, Fin (D i).size)).symm i
  exact (h j.1 j.2).mono (iInter_subset _ _)

theorem both {F : Domain X} (hD : Margins D) (hF : Margins F) : Margins (Interior.both D F) :=
  all (fun b => by cases b; exact hF; exact hD)

theorem window {v : X → ℝ} {ha : ∀ x, AnalyticAt ℝ v x} {r : ℝ}
    (h : Margins D) (hv : Formula D.U v) : Margins (Interior.window D v ha r) :=
  h.restrict ((Code.const _).sub hv.sq)

theorem amplitudes {n : ℕ} (δ : ℝ) : Margins (ampBox (n := n) δ) :=
  all fun i => whole.window (Code.var.proj i)

theorem model {n : ℕ} (h : Margins D) (δ : ℝ) : Margins (Model.domain (n := n) D δ) := by
  have hv (i : Fin 5) (U : Set (Model.Point X n)) : Formula U (Model.slots i) :=
    Code.first.snd.snd.proj i
  unfold Model.domain
  apply Margins.window _ Code.second
  apply Margins.window _ (hv 2 _)
  apply Margins.window _ (hv 1 _)
  apply Margins.window _ (hv 3 _)
  apply Margins.restrict _ (hv 4 _)
  apply Margins.restrict _ (hv 0 _)
  exact (h.pull Code.first.fst).both ((amplitudes _).pull Code.first.snd.fst)

end Margins

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

structure Written (T : Set Atom) (D : Datum P X Y) : Prop where
  equations : Code T D.dom.U D.f
  margins : Margins D.dom

theorem Written.basic {T : Set Atom} {D : Datum P X Y} (h : Written T D) : Code T D.dom.U D.basic :=
  h.equations.pair (Code.pi fun i => (h.margins i).widen (empty_subset _))

theorem Written.system {k : ℕ} {T : Set Atom} {L : Assembly.I k → Assembly.Rule P X}
    (h : ∀ i, Written T (L i)) : Written T (Assembly.system L) := by
  have hi (i) : Code T (Assembly.system L).dom.U (fun w => (L i).f (Assembly.input i w)) :=
    (h i).equations.comp (.linear _) (fun _ hu => (Domain.mem_all _ _).mp hu i)
  exact ⟨(Code.pi fun i => (hi i).fst).pair (Code.pi fun i => (hi i).snd),
    Margins.all fun i => (h i).margins.pull (.linear _)⟩

end Hilbert16.Interior.Bridge

