module

public import Hilbert16.Flags.Variations.Surplus

@[expose] public section

/-! Vary the ordinary part of a balanced input along a real curve.
Only independent slots through the current level need to remain fixed. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit Layout Transfer
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α κ Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
    [IsScalarTower ℝ ℂ Y] {f : Frame α} {m : Filter α} {n : ℕ}
    {L : Layout f m n} {i : Fin (n+1)} {l : Filter (κ × E)} {U : κ × E → ℝ}
    {bg : Fin (n+1) → Y → ℂ} {γ : κ → E → Point n Y}
    {place : κ × E → ℂ} {H : Site L i (uncurry γ) place l} {y : Y}
    {F : Point n Y → ℂ} {S : RowFormula n Y}
local notation "X" => Point n Y
local notation "R" => reset L i bg
local notation "z" => lowerPoint i ∘ uncurry γ

structure Sliding (L : Layout f m n) (i : Fin (n+1)) (bg : Fin (n+1) → Y → ℂ)
    (l : Filter (κ × E)) (γ : κ → E → Point n Y) : Prop where
  valid : ∀ᶠ x in l,∀ᶠ t in 𝓝 x.2,L.Balanced bg (γ x.1 t) ∧
    ∀ j ≤ i,¬L.dep j → (γ x.1 t).1 j = (γ x.1 x.2).1 j
  smooth : ∀ᶠ x in l,DifferentiableAt ℝ (Prod.snd ∘ γ x.1) x.2

def velocity (γ : κ → E → Point n Y) (d : E) (x : κ × E) := fderiv ℝ (Prod.snd ∘ γ x.1) x.2 d

def liveMap (L : Layout f m n) (i : Fin (n+1)) (bg : Fin (n+1) → Y → ℂ)
    (S : RowFormula n Y) (p : Point n Y) := fderiv ℝ (S.live ∘ reset L i bg) (lowerPoint i p)

def frozenMap (L : Layout f m n) (i : Fin (n+1)) (bg : Fin (n+1) → Y → ℂ)
    (S : RowFormula n Y) (p : Point n Y) := fderiv ℂ (S.frozen p ∘ reset L i bg) (lowerPoint i p)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Active.curve_formula (h : Active H bg y) (hs : samples L i (uncurry γ) place bg F S l) :
    H.masks.Formula (z) (fun _ => S.live ∘ R) (fun x => S.frozen (uncurry γ x) ∘ R) := by
  have hb : (z) =ᶠ[l] Reexpansion.read (fun _ => R) (z) := h.exacts.mono fun _ h => (reset_here h).symm
  exact ((H.formula hs).shift hb).comp (f := fun _ => R) (x := z) h.reset

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Active.curve_maps (h : Active H bg y) (hs : samples L i (uncurry γ) place bg F S l) :
    ExpBound l H.masks.V (liveMap L i bg S ∘ uncurry γ) ∧ ExpBound l H.masks.V (F ∘ uncurry γ) := by
  have hv := (h.curve_formula hs).pair 1 |>.exp
  refine ⟨(hv.size 1 le_rfl).of_le (.of_forall fun _ => (norm_iteratedFDeriv_one ..).ge),
    (hv.size 0 (by omega)).of_le ?_⟩
  filter_upwards [h.exacts,(H.equivalent.mp hs).2] with x hx hh
  rw [norm_iteratedFDeriv_zero]
  exact (congrArg norm ((hh.self_of_nhds _ hx rfl).trans (congrArg S.live (reset_here hx)).symm)).le

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Active.curve_loss (h : Active H bg y) (hs : samples L i (uncurry γ) place bg F S l)
    (hp : H.masks.Surplus U) (a : ℝ) : Rate l U a (fun x =>
      liveMap L i bg S (uncurry γ x) - (frozenMap L i bg S (uncurry γ x)).restrictScalars ℝ) := by
  have hc := h.curve_formula hs
  apply ((hp.loss (hc.pair 1) a).bound 1 le_rfl).of_le
  filter_upwards [(hc.pair 1).exp.regular,hc.hol] with x hx hh
  rw [norm_iteratedFDeriv_one]
  have hd := (hx.differentiableAt (by simp)).hasFDerivAt.sub
    (hh.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  exact (congrArg norm hd.fderiv).ge

theorem Sliding.differential (hg : Sliding L i bg l γ) (h : Active H bg y)
    (hs : samples L i (uncurry γ) place bg F S l) :
    ∀ᶠ x in l,DifferentiableAt ℝ (F ∘ γ x.1) x.2 ∧
      (∀ d,fderiv ℝ (F ∘ γ x.1) x.2 d = liveMap L i bg S (uncurry γ x) (0,velocity γ d x)) ∧
      ∀ v,sense L bg v F (uncurry γ x) = liveMap L i bg S (uncurry γ x) v := by
  have hc := h.curve_formula hs
  filter_upwards [hg.valid,hg.smooth,h.exacts,(H.equivalent.mp hs).2,
    (h.reset.pair 1).exp.regular,(hc.pair 1).exp.regular] with x hy hw hb he hr hd
  have hv := hd.differentiableAt (by simp)
  let u : E → X := fun t => (((z) x).1,(γ x.1 t).2)
  have hu : u x.2 = (z) x := rfl
  have du : HasFDerivAt u ((0 : E →L[ℝ] (Fin (n+1) → ℂ)).prod (fderiv ℝ (Prod.snd ∘ γ x.1) x.2)) x.2 :=
    (hasFDerivAt_const _ _).prodMk hw.hasFDerivAt
  have ht : Tendsto (R ∘ u) (𝓝 x.2) (𝓝 ((z) x)) := by
    have hh : R ((z) x) = (z) x := reset_here hb
    simpa only [hh] using hr.continuousAt.tendsto.comp (hu ▸ du.continuousAt.tendsto)
  have eq : F ∘ γ x.1 =ᶠ[𝓝 x.2] (S.live ∘ R) ∘ u := by
    filter_upwards [hy,ht.eventually he] with t hv ht
    apply ht _ hv.1
    change lowerPoint i (γ x.1 t) = lowerPoint i (L.rebuild bg (u t))
    conv_lhs => rw [← hv.1.fixed]
    apply L.lower_rebuild
    · intro j hj ha
      exact (hv.2 j hj ha).trans (ite_eq_left hj).symm
    rfl
  have hh := (hv.hasFDerivAt.comp x.2 du).congr_of_eventuallyEq eq
  exact ⟨hh.differentiableAt,fun d => congrArg (fun A : E →L[ℝ] ℂ => A d) hh.fderiv,
    fun v => sense_reads v hb rfl he hr.continuousAt hv⟩

end Hilbert16.Flags.Response
