module

public import Hilbert16.Flags.DressedArc
public import Hilbert16.Flags.NearestZero

@[expose] public section

/-! The nearest zero along a real transverse line
provides receding centers for the analytic arcs. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)

def moved (s : β → ℝ) (ht : Tendsto s m (𝓝 0)) : L.ArcCenters m B y :=
  { P with val := fun x => P.val x + s x • w
           near := by simpa only [zero_smul,add_zero] using P.near.add (ht.smul_const w) }

def varied : L.ArcCenters (m ×ˢ 𝓝 (0:ℝ)) B y where
  a := P.a ∘ Prod.fst
  far := P.far.comp tendsto_fst
  u := P.u ∘ Prod.fst
  lower := tendsto_fst.eventually P.lower
  val p := P.val p.1 + p.2 • w
  near := by
    have ht : Tendsto Prod.snd (m ×ˢ 𝓝 (0:ℝ)) (𝓝 0) := tendsto_snd
    simpa only [zero_smul,add_zero,comp_apply] using (P.near.comp tendsto_fst).add (ht.smul_const w)

def transverse (x : β) (s : ℝ) := (P.field bg F x (P.u x,lift (P.val x+s • w))).re

def move (x : β) := nearestZero (P.transverse bg w F x)

variable {bg w F} {c : ℝ} [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  {W₀ : Filter (Point n (ι → ℂ))} (hp : L.PivotProfile y bg (lift w) F c W₀)
include hg hs hp

theorem vanishing : Tendsto (F ∘ P.center bg) m (𝓝 0) := by
  let q := fun (_ : ℕ) (_ : β) => (0:ι → ℝ)
  have he := P.negligible q 1 hg hs Nat.one_pos (fun _ _ => tendsto_const_nhds) hp 0
  refine he.congr' (.of_forall fun x => ?_)
  have ht : (P.sample q 1 x).path y 1 0 (P.u x:ℂ) = lift (P.val x) := (P.sample q 1 x).first y 1
  rw [iteratedDeriv_zero,onPath,ht];rfl

theorem real_solve :
    Tendsto (P.move bg w F) m (𝓝 0) ∧
    (∀ᶠ x in m,P.transverse bg w F x (P.move bg w F x) = 0) ∧
    ∀ᶠ p in m ×ˢ 𝓝 0,P.transverse bg w F p.1 p.2 = 0 → p.2 = P.move bg w F p.1 := by
  let Q := P.varied w
  let d := fun p => (L.forced bg (0,lift w) F (Q.center bg p)).re
  have ht : Tendsto d (m ×ˢ 𝓝 0) (𝓝 c) := continuous_re.continuousAt.tendsto.comp (hp.speed.comp (Q.test hg hs hp))
  refine nearestZero.real_solve (ofReal_ne_zero.mp hp.unit) ?_ ht ?_
  · filter_upwards [Q.regular hg hs hp] with p hh
    let S := fun s : ℂ => ((P.u p.1:ℂ),lift (P.val p.1)+s • lift w)
    have hS : S (p.2:ℂ) = Q.base p := Prod.ext rfl (lift_move ..).symm
    have hD : HasDerivAt S (0,lift w) (p.2:ℂ) := by
      simpa only [one_smul] using (hasDerivAt_const (p.2:ℂ) (P.u p.1:ℂ)).prodMk
        (((hasDerivAt_id' (p.2:ℂ)).smul_const (lift w)).const_add (lift (P.val p.1)))
    have hv := hh.1.differentiableAt.hasFDerivAt
    rw [← hS] at hv
    have hc := hv.comp_hasDerivAt _ hD
    rw [hS,hh.2] at hc
    have he : (fun t : ℝ => ((Q.field bg F p ∘ S) t).re) = P.transverse bg w F p.1 := by
      funext t
      rw [transverse,lift_move];rfl
    rw [← he];exact hc.real_of_complex
  refine (continuous_re.continuousAt.tendsto.comp (P.vanishing hg hs hp)).congr' (.of_forall fun x => ?_)
  simp only [transverse,zero_smul,add_zero];rfl

def solved : L.ArcCenters m B y := P.moved w (P.move bg w F) (P.real_solve hg hs hp).1

theorem solved_eq (hr : (P.solved hg hs hp).RealField bg F) :
    ∀ᶠ x in m,F ((P.solved hg hs hp).center bg x) = 0 := by
  filter_upwards [hr,(P.real_solve hg hs hp).2.1] with x hr he
  exact Complex.ext he hr.self_of_nhds

end Hilbert16.Flags.Layout.ArcCenters


