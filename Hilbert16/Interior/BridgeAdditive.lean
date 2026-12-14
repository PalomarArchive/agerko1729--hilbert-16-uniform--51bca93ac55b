module

public import Hilbert16.Interior.BridgeCoefficients
public import Hilbert16.Interior.BridgeGraph

@[expose] public section

/-! # Structural action arguments on the graph of a damped transfer -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac Hilbert16.Interior.Additive
variable {P Q X : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {U : Set X} {m n : ℕ}

theorem Margins.additive (q d : ℝ) : Margins (Additive.domain q d) := by
  unfold Additive.domain
  exact ((whole.restrict (Code.first.sub (.const q))).restrict (Code.second.fst.sub Code.first)).window Code.second.snd

theorem Margins.inputBox {O : Domain Q} (h : Margins O) (a b q d : ℝ) : Margins (Additive.inputBox (n := n) O a b q d) := by
  unfold Additive.inputBox
  exact ((h.pull Code.first.fst).both (((amplitudes a).pull Code.first.snd.fst).both
    ((additive q d).pull Code.first.snd.snd))).window Code.second

theorem Code.action {t : X → ℝ} (h : Formula U t) (e : Bool) : Formula U (fun x => Additive.action e (t x)) := by
  cases e
  · exact h.neg.exp
  exact h.exp

theorem Framed.secure {D : Frame P} (h : Framed D) (e : Bool) (g : P →L[ℝ] Box.Params Q n) :
    Framed (Additive.secure D e g) := by
  have hd : Formula D.region.U (detuning D e g) :=
    (Code.first.apply g).snd.snd.div (h.t.action e) (fun _ _ => (Real.exp_pos _).ne')
  unfold Additive.secure
  refine ⟨?_,h.t.mono inter_subset_left,h.z.mono inter_subset_left⟩
  dsimp only
  exact h.region.restrict ((Code.const _).sub hd.sq)

variable (e : Bool)

theorem additive_data : Formula univ (Additive.data e) := by
  have hq : Formula univ (fun x : ℝ × Plane => q e x.2) := (Code.second.peak e).action e
  have hL : Formula univ (fun x : ℝ × Plane => length x.2) := Code.second.snd.sub Code.second.fst
  exact hq.pair (((hq.mul hL.exp).add (Code.first.mul hL)).pair (Code.first.div hq fun _ _ => (q_pos _ _).ne'))

theorem openValid : IsOpen {w | Valid e w} := by
  have h : Continuous (fun w : ℝ × Plane => length w.2) := by unfold length; fun_prop
  have hd : Continuous (fun w : ℝ × Plane => |w.1/q e w.2|) := by
    have hv : Continuous (Additive.data e) := continuous_iff_continuousAt.mpr fun _ => (analytic_data e _).continuousAt
    exact hv.snd.snd.abs
  exact (isOpen_lt continuous_const h).inter (isOpen_lt hd continuous_const)

theorem upper_data : Formula {w | Valid e w} (fun w => upper (Additive.data e w)) := by
  have hq := (additive_data e).fst
  have hL : Formula univ (fun x : ℝ × Plane => length x.2) := Code.second.snd.sub Code.second.fst
  refine ((hq.mul hL.exp).mono (subset_univ _)).congr (openValid e) ?_
  intro x hx
  dsimp only
  rw [Additive.upper,(show Valid e x from hx).span_eq]
  rfl

theorem endUnit_data (r : ℝ) : Formula {w | Valid e w} (fun w => endUnit r (Additive.data e w)) := by
  have hm {w} (h : Valid e w) : 0 < corrected (Additive.data e w) := h.corner.pos.trans_le h.corner.order
  have hv := (upper_data e).div ((additive_data e).snd.fst.mono (subset_univ _)) (fun _ h => (hm h).ne')
  exact ((Code.const r).mul (hv.log (fun _ h => div_pos (mul_pos (q_pos _ _) (Real.exp_pos _)) (hm h)))).exp

theorem additive_coeff (B : Box Q n) :
    Formula {w | Valid e (w.1.2.2,w.2)} (Additive.coeff e B) := by
  let V := {w : Box.Params Q n × Plane | Valid e (w.1.2.2,w.2)}
  have hk : Formula V (fun w => (w.1.2.2,w.2)) := Code.first.snd.snd.pair Code.second
  have ha := (amplitudes B).mono (subset_univ V)
  have hu (r) := (endUnit_data e r).comp hk (fun _ hx => hx)
  refine Code.first.fst.pair ((Code.pi fun i => ?_).pair (hk.map (additive_data e)))
  exact (ha.proj i).ite _ ((ha.proj i).mul (hu _))

end Hilbert16.Interior.Bridge
