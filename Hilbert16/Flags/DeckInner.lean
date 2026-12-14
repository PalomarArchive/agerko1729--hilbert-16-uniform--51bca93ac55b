module

public import Hilbert16.Flags.DeckCover

@[expose] public section

/-! A higher active gate sits in the geometric sector and retains
a positive margin. Its transition belt falls below margin one. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "P" => D.sample bg B

variable {M : ℝ} 
local notation "X" => D.sample bg B
local notation "R" => D.stage bg B
local notation "V" => D.shift bg
local notation "b" => (fun ε t => background bg (V ε t))
local notation "b₀" => (background bg D.seed)

variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
local notation "ℛ" => Moving.points T 0 (Moving.zone T i)

local notation "C" => D.channel bg i T
local notation "t" => (Fin.val i+1)
local notation "g" => D.actual bg ε t

variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)

variable {j : Fin (n+1)}
local notation "χ" => D.gates bg ε
local notation "W" => (fun j => D.shift bg ε (Fin.val j+1))

def inner (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (ε : ℝ) (T : L.Roaming m A R₀ U q 0)
    (i j : Fin (n+1)) := T.points 0 (T.zone i) ⊓ 𝓟 {x | Highest (D.gates bg ε x.1) x.2 j}

local notation "S" => D.inner bg ε T i j
include h hR H G
lemma Bounds.inner (he : ε ≤ 1/10) : ∀ᶠ x in S,x.2 ∈ (T.D x.1).zone j ∧ ε/8 ≤ (T.D x.1).margin j x.2 ∧
    (¬χ x.1 j =ᶠ[𝓝 x.2] 1 → (T.D x.1).margin j x.2 ≤ 1) ∧
    L.junctionWeight (T.a x.1) (T.b x.1) j x.2.re ≤ 2*(X).depthCost j x := by
  have hsub : S ≤ ℛ := inf_le_left
  have h₀ : Tendsto id S Ω := tendsto_id.mono_left (hsub.trans (h.late hR))
  have hT := h₀.eventually (H.draft.tapers H.analytic H.symmetry H.rows H.fixed H.ample H.low G.small)
  have hs : ∀ᶠ x in S,Highest (χ x.1) x.2 j := le_principal_iff.mp inf_le_right
  have hc : ∀ᶠ x in S,x.2 ∈ L.targetCore (D.a x.1) (b₀ x.1) B j (ε/4) :=
    (hT.and hs).mono fun _ ht => (ht.1.highest ht.2).1
  obtain ⟨Y⟩ := (H.draft.sampling.reindex h₀).attains H.analytic H.symmetry
  obtain ⟨hv,hv'⟩ := G.stages 0 S h₀ (.of_forall fun _ => .inl rfl)
  obtain ⟨Z⟩ := hv.attains H.analytic H.symmetry
  have hε : ε/8 ∈ Ioc (0:ℝ) 1 := ⟨by linarith [G.small.1],by linarith⟩
  have hC := hv'.symm.reverse_core Z hε.1.le (by linarith [G.small.1] : ε/8 < ε/4) (i:=j) hc
  have hw : ∀ᶠ x in S,|x.2.im| * (X).speed j x ≤ 2 := hc.mono fun _ ht => ht.1.2.1
  have hy := TargetFamily.shifted_depth (Y.grows j) (hv'.speed j) (hv'.cost Y hw) hε.1
  have hAt := ((T.anchor 0 (T.zone i)).eventually h).filter_mono hsub
  have hcore : ∀ᶠ x in S,x.2 ∈ (T.D x.1).core j (ε/8) := by
    filter_upwards [hC,hAt,(T.here 0 _).filter_mono hsub] with x hc he hl
    apply ((T.D x.1).core_iff hε).mpr
    change x.2 ∈ L.targetCore (T.a x.1) (T.b x.1) R₀ j (ε/8)
    rw [he.1,he.2]
    exact ⟨⟨(T.back _ _).le.trans hl.2,hc.1.2⟩,hc.2⟩
  have hzone := T.every.mp ((T.here 0 (T.zone j)).filter_mono (T.core_zone j 0 hε))
  filter_upwards [hAt,hT,hs,hcore,hy,((T.anchor 0 (T.zone i)).eventually hzone).filter_mono hsub,
    (T.here 0 _).filter_mono hsub,h₀.eventually (H.seam_rule G.small),Y.depth_floor (i:=j) hw,(Y.grows j).eventually_gt_atTop 0]
    with x hAt hT hs hc hy hzone hl hseam hf hspeed
  refine ⟨(hzone _ hc hl.2).1,(((T.D x.1).core_iff hε).mp hc).2,fun hh => ?_,?_⟩
  · have ht : (X).depthTilt j x < 5*ε := (hT.highest_belt hs hh).2.2.1.2
    have hb : |(R ε 0).depthTilt j x - (X).depthTilt j x| ≤ ε/8 := hy.2.2.2
    have ha : (T.D x.1).margin j x.2 = (R ε 0).depthTilt j x := by
      rw [TestPath.margin,hAt.1,hAt.2]
      rfl
    rw [ha]
    linarith [(abs_le.mp hb).2]
  simp only [id_eq] at hseam
  rw [hAt.1,hAt.2,junctionWeight,rate,(hseam 0 j).eq_of_nhds,(hseam 0 j).deriv_eq]
  change (X).weight j x / (X).speed j x ≤ 2 * (‖((X).point x).1 j‖/(X).speed j x)
  change 0 < (X).speed j x at hspeed
  change (X).weight j x/2 ≤ ‖((X).point x).1 j‖ at hf
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right hspeed]
  linarith

end Deck
end Hilbert16.Flags.Layout


