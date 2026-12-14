module

public import Hilbert16.Flags.Variations.Sliding
public import Hilbert16.Flags.Variations.TipProjection

@[expose] public section

/-! The real differential of an ordinary endpoint can be evaluated
on either lateral determination. The first slot holds its sign fixed. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit Layout Transfer
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α κ ι : Type} [Fintype ι] {f : Frame α} {m : Filter α} {n : ℕ}
    {L : Layout f m n} {i : Fin (n+1)} {l : Filter (κ × E)} {U : κ × E → ℝ}
    {bg : Fin (n+1) → (ι → ℂ) → ℂ} {γ : κ → E → Point n (ι → ℂ)}
    {place : κ × E → ℂ} {H : Site L i (uncurry γ) place l} {y : ι → ℂ}
    {F : Point n (ι → ℂ) → ℂ} {S : RowFormula n (ι → ℂ)}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)

variable {T : GraphTangent n ι} {J : Set (ι → ℂ)} {D : Tree n (ι → ℂ) 0} {s : κ × E → ℂ} {d : E}

structure TipFollowing (l : Filter (κ × E)) (γ : κ → E → X)
    (y : Y) (s : κ × E → ℂ) (T : GraphTangent n ι) (d : E) : Prop where
  fixed : ∀ᶠ x in l,∀ᶠ t in 𝓝 x.2,Tree.sign (γ x.1 t) = Tree.sign (γ x.1 x.2)
  base : Tendsto (fun x => (uncurry γ x).2) l (𝓝 y)
  smooth : ∀ᶠ x in l,DifferentiableAt ℝ (Prod.snd ∘ γ x.1) x.2
  tracked : ∀ᶠ x in l,velocity γ d x = s x • T.tip (uncurry γ x).2

theorem Sliding.tip {P : Profile n ι} {u : Y}
    (hg : Sliding L i bg l γ) (hb : Tendsto (fun x => (uncurry γ x).2) l (𝓝 y))
    (ht : ∀ᶠ x in l,P.OnTip L bg (uncurry γ x).2 (velocity γ d x))
    (ho : ∀ᶠ x in l,velocity γ d x - s x • u ∈ P.offsets) :
    TipFollowing l γ y s (P.motion L bg u) d := by
  refine ⟨?_,hb,hg.smooth,(ht.and ho).mono fun x hx => hx.1.motion hx.2⟩
  filter_upwards [hg.valid] with x hx
  filter_upwards [hx] with t ht
  unfold Tree.sign
  rw [ht.2 0 (Fin.zero_le i) L.zero_free]

variable (h : TipFollowing l γ y s T d) (hy : y ∈ J) (hf : D.Legal J)
include h hy hf

theorem TipFollowing.slow (hu : Tendsto U l atTop) : Rate l U 0 (D.root ∘ uncurry γ) := by
  cases D with
  | pair F =>
    have ha := eventually_all.mpr (fun t => ((hf t y hy).continuousAt.tendsto.comp h.base).norm.eventually_le_const
      (lt_add_one ‖F t y‖))
    refine Rate.bounded hu (B:=max (‖F true y‖+1) (‖F false y‖+1)) ?_
    filter_upwards [ha] with x hx
    change ‖F (Tree.sign (uncurry γ x)) (uncurry γ x).2‖ ≤ _
    cases Tree.sign (uncurry γ x) with
    | true => exact (hx true).trans (le_max_left ..)
    | false => exact (hx false).trans (le_max_right ..)

theorem TipFollowing.derivative :
    ∀ᶠ x in l,DifferentiableAt ℝ (D.root ∘ γ x.1) x.2 ∧
      fderiv ℝ (D.root ∘ γ x.1) x.2 d = s x*T.sense L bg 0 D.root (uncurry γ x) := by
  cases D with
  | pair F =>
    have ha := eventually_all.mpr (fun t => h.base.eventually (hf t y hy).eventually_analyticAt)
    filter_upwards [h.fixed,h.smooth,h.tracked,ha] with x hx hm ht ha
    let g := F (Tree.sign (γ x.1 x.2))
    have he : (Tree.pair F).root ∘ γ x.1 =ᶠ[𝓝 x.2] g ∘ (Prod.snd ∘ γ x.1) := by
      filter_upwards [hx] with t ht
      exact congrArg (fun k => F k (γ x.1 t).2) ht
    have hd := ((ha (Tree.sign (γ x.1 x.2))).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x.2 hm.hasFDerivAt
    have hd' := hd.congr_of_eventuallyEq he
    refine ⟨hd'.differentiableAt,?_⟩
    rw [hd'.fderiv]
    change fderiv ℂ g (uncurry γ x).2 (velocity γ d x) = s x*fderiv ℂ g (uncurry γ x).2 (T.tip (uncurry γ x).2)
    rw [ht,map_smul,smul_eq_mul]

end Hilbert16.Flags.Response
