module

public import Hilbert16.Flags.Variations.GridMove
public import Hilbert16.Flags.Variations.RecoverBreadth
public import Hilbert16.Flags.Variations.SideGrowth

@[expose] public section

/-! An exponential displacement fits in every prescribed power
of the angular height on the eligible portion of a trace. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Response TrialSegment Spectrum Implicit Deck TargetFamily
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
variable {M A B p : ℝ} {d k r : ℕ} {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β→ℂ→ι→ℂ}
  {P : Profile n ι} {v : ι→ℂ} {R : L.Register bg y} {W : Set α} {a b : β→Point n (ι→ℂ)}
local notation "𝒂" => (P.regained bg T i)
local notation "𝒃" => (P.lowerAt bg T i)
local notation "S" => (T.sweep bg v (T.heightPow k))
local notation "𝒦" => (discs e (T.heightPow k))
local notation "𝒢" => (fun x => P.arc L bg i v (a x))
local notation "Γ" => (fun x => P.swing L bg i v (b x))
attribute [local irreducible] sampleBorder

def radiusAt (i : Fin (n+1)) (w : X) := Real.exp (-height i w)

def eligible (i : Fin (n+1)) (a : β → X) (e : Filter β) := e ⊓ 𝓟 {x | broadInput i (a x)}

omit [Fintype ι] in
lemma radiusAt_le (N : ℕ) (hs : SideGrowth y i a e) :
    ∀ᶠ x in e,radiusAt i (a x) ≤ |(recoveredPlace (a x)).im|^N := by
  filter_upwards [hs.cost.slow_pow hs.large N (-1) (by norm_num),hs.off] with x hx hh
  simp only [inv_pow,Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (abs_nonneg _) _)),
    neg_neg,one_mul,comp_apply] at hx
  rw [radiusAt,Real.exp_neg]
  exact (inv_le_comm₀ (Real.exp_pos _) (pow_pos (abs_pos.mpr hh) _)).mpr hx

variable [l.NeBot] (hc : L.FreezeContext M y bg) (hA : M≤A) (hp : 2 ≤ p)
   (ht : P.Landing bg y T φ k) (he : Carries T A p i e) (ha : a =ᶠ[e] P.regained bg T i)
include ht he ha
omit [l.NeBot] in
lemma Landing.free_zero : ∀ᶠ x in e,(a x).1 0 = (T.point x).1 0 := by
  filter_upwards [ha,ht.target.reach.filter_mono he.base] with x ha hx
  rw [ha,hx.point]
  simp only [regained,jointPoint,L.jointPath_free L.zero_free (fun _ _ => 0),comp_apply]

include hc hA hp
theorem Landing.angle : ∀ᶠ x in e,(recoveredPlace (a x)).im = (T.place x).im := by
  obtain ⟨_,hq⟩ := ht.seed.recedes
  filter_upwards [ht.free_zero he ha,(ht.target.part_place hc hq hA hp i ⟨one_pos,le_rfl⟩).filter_mono
    (he 1 one_pos)] with x hx ht
  rw [recoveredPlace,hx];exact ht

theorem Landing.width_at (hs : i≠0 → SideGrowth y i a e) :
    ∀ᶠ x in eligible i a e,radiusAt i (a x) ≤ T.heightPow k x := by
  apply eventually_inf_principal.mpr
  by_cases hi : i=0
  swap
  · filter_upwards [radiusAt_le (k+3) (hs hi),ht.angle hc hA hp he ha] with x hx hh _
    rw [hh] at hx;exact hx
  subst i
  rcases m.eq_or_neBot with h₀|h₀
  · simp [bot_unique (he.base.trans_eq h₀)]
  obtain ⟨_,hq⟩ := ht.seed.recedes
  obtain ⟨_,F,_⟩ := ht.target.fixedTest hq hc.analytic hc.symm hc.fixed hA univ_mem 0 hp
  have hv := he 1 one_pos
  have hP := ((F.part 0 ⟨one_pos,le_rfl⟩).mono_right (F.family.active_zone 0 1 0)).mono_left hv
  filter_upwards [ht.free_zero he ha,(ht.target.part_breadth (T:=F) hc hq hA hp).filter_mono hv,
    hP.eventually (F.family.height_bound 0 0 (k+3) one_pos),F.same_point.filter_mono he.base]
      with x hx hb hw hf hu
  have hu' := hu rfl
  simp only [recoveredPlace,hx] at hu'
  have hz := hw (hu'.trans_eq hb)
  have ht' : F.family.re 0 (T.select x) = height 0 (a x) := (congrArg (height 0) hf).trans (congrArg re hx.symm)
  rw [one_mul,ht'] at hz
  rw [radiusAt,Real.exp_neg,←one_div,div_le_iff₀ (Real.exp_pos _)]
  exact hz

end Hilbert16.Flags.Layout.Profile
