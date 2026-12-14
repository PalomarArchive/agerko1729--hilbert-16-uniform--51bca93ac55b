module

public import Hilbert16.Interior.BridgeAdditive

@[expose] public section

/-! # Structural coefficient maps for the additive annulus -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac Hilbert16.Interior.Additive
variable {Q X : Type}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {U : Set X} {m n : ℕ}

theorem affine_data : Formula {w | Positive w} Additive.affine := by
  let V := {w | Positive w}
  have ha : Formula V (fun w => w.2.1) := Code.second.fst
  have hb : Formula V (fun w => w.2.2) := Code.second.snd
  have hp (w) (h : w ∈ V) : 0 < w.2.1 := h.pos
  have ht := (hb.div ha fun w h => (hp w h).ne').log fun w h => div_pos ((hp w h).trans h.up) (hp w h)
  exact ha.pair ((hb.add (Code.first.mul ht)).pair (Code.first.div ha fun w h => (hp w h).ne'))

theorem normalize_data (e : Bool) (r β : ℝ) : Formula {w | Corner w} (normalize e r β) := by
  let V := {w | Corner w}
  have ha : Formula V (Additive.anchor e) := by cases e; exact Code.second.fst; exact Code.first
  have hb : Formula V lower := Code.first
  have hd : Formula V delta := Code.second.snd
  have hx := ha.log fun _ h => (show Corner _ from h).anchor_pos e
  have hy := hb.log fun _ h => (show Corner _ from h).pos
  exact (((Code.const β).mul hx).add ((Code.const _).mul (ha.add ((hd.mul hb).mul hy)))).exp

theorem list_data (D : ListData n) {a : X → Amplitudes n} {v : X → Params}
    (ha : Formula U a) (hv : Formula U v) (hc : ∀ x ∈ U, Corner (v x)) :
    Formula U (fun x => D.coeff (a x) (v x)) :=
  Code.pi fun i => (ha.proj i).mul ((normalize_data _ _ _).comp hv hc)

theorem annulus_coeff (S : Profile m) (E : Profile n) (β : Amplitudes n) :
    Formula {w | Positive (w.1.2.2,w.2)} (Annulus.coeff (Q := Q) S E β) := by
  let V := {w : Annulus.Info Q m n × Plane | Positive (w.1.2.2,w.2)}
  have hk : Formula V (fun w => (w.1.2.2,w.2)) := Code.first.snd.snd.pair Code.second
  have hv := affine_data.comp hk (fun _ h => h)
  have hc (w) (h : w ∈ V) := (show Positive (w.1.2.2,w.2) from h).corner
  exact (Code.first.fst.fst.pair (list_data _ Code.first.fst.snd hv hc)).pair
    ((list_data _ Code.first.snd.fst hv hc).pair hv)

theorem Margins.annulus {O : Domain Q} {S : Profile m} {E : Profile n} {β : Amplitudes n} {K : Set Q}
    {d ρ R δ : ℝ} {f : KernelArg (Annulus.Ordinary Q m) n → ℝ} (h : Margins O)
    (A : Annulus.Kit f K d ρ R S E β) : Margins (A.dom O δ) :=
  ((h.pull Code.first).both ((amplitudes _).pull Code.second)).inputBox _ _ _ _

end Hilbert16.Interior.Bridge

