module

public import Hilbert16.Flags.LevelSolution
public import Hilbert16.Flags.PartialRegion

@[expose] public section

/-! Smoothness and the equation for the intermediate
solution on its active region. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.BandRoot
variable {H : ℂ × ℂ → ℂ} {g : ℂ → ℂ} {u : ℝ} {z : ℂ}

lemma Germ.smooth_seed (h : Germ H g u) (hu : z.re = u) (d N : ℕ) : ContDiffAt ℝ N (seed H d) z := by
  subst u
  have hr : ContDiffAt ℝ N Complex.re z := reCLM.contDiff.contDiffAt
  have hi : ContDiffAt ℝ N Complex.im z := imCLM.contDiff.contDiffAt
  refine ((h.regular.contDiffAt (n:=N)).comp z hr).add (ContDiffAt.sum fun j _ => ?_)
  have he := ((h.jet_regular (j.val+1)).contDiffAt (n:=N)).comp z hr
  exact ((hi.pow _).div_const _).smul (contDiffAt_const.mul he)

end Hilbert16.Flags.BandRoot
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)

variable {P bg w F φ U i d} {v : β → ℝ} {V : Tree n (ι → ℂ) (n+1)}
  {c A p M : ℝ} {S : RowFormula n (ι → ℂ)} [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.RowPivot y bg w U V c A) (hi : L.incoming y bg U.root)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
  (hM : L.Fixed M) (hA : M ≤ A) (h₂ : 2 ≤ p) (hd : p ≤ (d:ℝ)) (hj : i < Fin.last n)
  (hf : L.RowFreezes bg y A i (U.centerRow i) S)
local notation "T" => P.provision bg w U.root φ (d+2)
local notation "X" => P.scene bg T v
local notation "z" => P.atHeight v
local notation "s" => P.adjustment bg w φ U i (d+2)
local notation "a" => P.input bg T
local notation "r" => TargetFamily.discSize X (d+3)
include hg hs hp hi ha hb hv hM hA h₂ hd hj hf

local notation "R" => P.layer bg w φ U i (d+2)

theorem Data.layer_smooth :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N : ℕ,0 < N → ∀ᶠ x in (X).part A p i δ,
      ContDiffAt ℝ N (s x) (z x) ∧ ContDiffAt ℝ N (R x) (z x) ∧
      ∀ᶠ t in 𝓝 (z x), U.centerRow i (P.input bg R x t) = 0 := by
  let hp' := hp.outer.profile
  obtain ⟨g,h⟩ := ha.branch hg hs hp' hi
  obtain ⟨⟨Q,C,hr,hQ⟩,_⟩ := ha.regionsAt hg hs hp' hi hb hv (d+2) (by omega)
  have he := near_background hg (hr.target_limit.congr' hQ.target)
  filter_upwards [TestPath.small_parameters one_pos,ha.layer_disc hg hs hp hi hb hv hM hA h₂ hd hj hf] with δ hδ hs' N hN
  have ht := hQ.active_free (i:=i) hr hg hs hM hA h₂ hδ
  filter_upwards [hs'.2 N,ht,he.filter_mono TargetFamily.part_le,
    (Corrects.agrees hg hs hp' ha h).filter_mono TargetFamily.part_le,
    (hb.regular hv).filter_mono TargetFamily.part_le] with x hx ht he hs hr
  have h₁ : ContDiffAt ℝ N (T x) (z x) :=
    hr.restrictScalars.contDiffAt.add ((hs.smooth_seed (point_re _ _) (d+2) N).smul contDiffAt_const)
  have h₂ : ContDiffAt ℝ N (lowerPoint i ∘ a x) (z x) := by
    have hj' := L.joint_lower bg he ht
    change ContDiffAt ℝ N ((lowerPoint i ∘ L.jointPoint bg (P.a x)) ∘ fun t => (t,T x t)) (z x)
    exact (hj'.restrictScalars.contDiffAt (n:=N)).comp (z x) (contDiffAt_id.prodMk h₁)
  obtain ⟨h₃,h₄⟩ := nearest_along (a x) hN hx.inside hx.zero hx.trial hx.regular hx.analytic h₂
  refine ⟨h₃,h₁.add (h₃.smul contDiffAt_const),?_⟩
  filter_upwards [h₄] with t ht
  rw [trialField,input,L.joint_trial] at ht
  exact ht

end Hilbert16.Flags.Layout.ArcCenters


