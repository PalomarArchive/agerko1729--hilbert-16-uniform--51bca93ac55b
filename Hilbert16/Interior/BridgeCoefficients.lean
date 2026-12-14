module

public import Hilbert16.Interior.BridgeDomain
public import Hilbert16.Interior.BridgeLog

@[expose] public section

/-! # Structural coefficients and margins of box and damped rules -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac
variable {Q X Y : Type}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {U : Set X} {T : Set Atom} {m n : ℕ}

theorem Code.ite (p : Prop) [Decidable p] {f g : X → Y} (hf : Code T U f) (hg : Code T U g) :
    Code T U (fun x => if p then f x else g x) := by
  split <;> assumption

theorem Code.peak {t : X → Plane} (ht : Code T U t) (e : Bool) : Code T U (fun x => Interior.peak e (t x)) :=
  ht.fst.ite _ ht.snd

theorem Code.wave {r t : X → ℝ} (e : Bool) (hr : Code T U r) (ht : Code T U t) :
    Code T U (fun x => Interior.wave e (r x) (t x)) :=
  ((hr.neg.ite _ hr).mul ht).exp

variable (B : Box Q n)

theorem amplitudes : Formula univ (fun w : Box.Params Q n × Plane => B.amplitudes w.1 w.2) :=
  Code.pi fun i => (Code.first.snd.fst.proj i).mul (Code.wave _ (.const _) (Code.second.peak _))

theorem amount : Formula univ (fun w : Box.Params Q n × Plane => B.amount w.1 w.2) :=
  Code.first.snd.snd.mul (Code.wave _ (.const _) (Code.second.peak _))

theorem box_coeff (long : Bool) : Formula univ (B.coeff long) := by
  have hL : Formula univ (fun w : Box.Params Q n × Plane => w.2.2-w.2.1) := Code.second.snd.sub Code.second.fst
  have hb := amount B
  refine Code.first.fst.pair ((amplitudes B).pair (Code.pi fun i => ?_))
  fin_cases i
  · exact hL
  · exact (Code.const 0).ite _ (hL.mul hb)
  · exact hb.ite _ (.const 0)
  · exact hb.ite _ (.const 0)
  exact .const 1

theorem root_coeff (D : Damped Q n) : Formula univ D.coeff := by
  have hL : Formula univ (fun w : Box.Params Q n × Plane => w.2.2-w.2.1) := Code.second.snd.sub Code.second.fst
  have hb := amount D.toBox
  exact Code.first.fst.pair ((amplitudes D.toBox).pair (hL.pair (hb.ite _ (hL.mul hb))))

theorem root_encode (D : Damped Q n) : Formula univ D.encode := by
  have hL : Formula univ (fun w : Damped.Independent Q n => w.2.2.1) := Code.second.snd.fst
  have hb : Formula univ (fun w : Damped.Independent Q n => w.2.2.2) := Code.second.snd.snd
  refine Code.first.pair (Code.second.fst.pair (Code.pi fun i => ?_))
  fin_cases i
  · exact hL
  · exact .const 0
  · exact .const 0
  · exact .const 1
  exact (hL.mul hb).ite _ hb

variable {B} {D : Damped Q n} {O : Domain Q} {K : Set Q} {ρ R : ℝ} {J : Domain Plane}

theorem Margins.box (h : Margins O) (A : B.Kit O K ρ R) (long : Bool) : Margins (A.domain long) := by
  unfold Box.Kit.domain
  have ht (i) (U : Set (Model.Point Q n)) : Formula U (Model.slots i) := Code.first.snd.snd.proj i
  apply ((h.model _).window (ht 3 _)).restrict
  exact ((ht 0 _).sub (.const _)).ite _ ((Code.const _).sub (ht 0 _))

theorem Margins.root (h : Margins O) (A : D.Kit O K ρ R) (hJ : Margins J) : Margins (A.domain J) := by
  unfold Damped.Kit.domain
  exact ((h.model _).pull ((Code.first.map (root_encode D)).pair Code.second)).both (hJ.pull Code.first.snd.snd)

end Hilbert16.Interior.Bridge

