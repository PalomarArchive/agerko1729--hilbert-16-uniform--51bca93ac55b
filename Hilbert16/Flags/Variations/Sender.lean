module

public import Hilbert16.Flags.Variations.Launch
public import Hilbert16.Flags.Variations.WalkSweep

@[expose] public section

/-! Return of every eligible displacement to the pool and to
individual registered edges. -/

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

local notation "𝓦" => (height i ∘ a)
local notation "𝒅" => (discs e (radiusAt i ∘ a))
local notation "𝒆" => (eligible i a e)
local notation "𝒖" => (uncurry 𝒢)
local notation "𝒘" => (uncurry Γ)

variable [l.NeBot] {Z : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
  {G : Set (L.RaySet bg y)} {tag : β→α × ℂ} {j : Junction n (ι→ℂ)}
local notation "𝓡" => (Outward.triple Z E G)
local notation "𝓣" => (Outward.together Z E G)
local notation "Ω" => TracePoint n Y (α × ℂ)
local notation "𝓜" => (discs 𝒆 (radiusAt i ∘ a))

def Sender (P : Profile n ι) (Z : Set (Deck.SampleSet L bg y)) (E : Set (TestPath.FixedSet L bg y))
    (G : Set (L.RaySet bg y)) (A B p : ℝ) (k : ℕ) (W : Set α) :=
  p+1 ≤ (k:ℝ) ∧ ∃ d r s : ℕ,0<d ∧ d≤k ∧ 0<s ∧ s≤k ∧
    P.PinAccuracy L bg y B A (p+2) d W r (r+1) ∧ P.Returns L bg y B A (p+2) s W Z E G

theorem Launch.empty (he : e=⊥) : P.Launch Z E G i v a b tag e := by
  have hh : 𝒆=⊥ := bot_unique (inf_le_left.trans_eq he)
  have h₀ : 𝓜=⊥ := map_eq_bot_iff.mp (bot_unique ((discs.base (r:=radiusAt i ∘ a)).trans_eq hh))
  refine ⟨by simp [hh],by simp [he],h₀.symm ▸ tendsto_bot,?_⟩
  intro s hs u w _ _ _
  have ht : s=⊥ := bot_unique (hs.trans_eq h₀)
  have hb : L.SingleBorder y bg i true (map u s) :=
    (L.commonRim_single y bg 0 i 2 le_rfl).mono (by simp [ht])
  exact pool_pairs (tag:=tag ∘ Prod.fst) (by rw [ht];exact tendsto_bot) hb

theorem Sender.launch (h : P.Sender Z E G A B p k W) (ht : P.Landing bg y T φ k)
    (ho : P.OrdinaryReady (lift y)) (hs : P.Safety R) (hv : P.Limited R v) (hR : (𝓡).Fewer R)
    (hc : L.FreezeContext M y bg) (hA : M≤A) (hp : 2 ≤ p) (hw : ∀ᶠ x in m,T.anchor x ∈ W)
    (he : Carries T A (p+1) i e) (he' : Carries T A (p+1) (prev i) e)
    (hu : Tendsto 𝓦 e atTop) (hh : i≠0 → SideGrowth y i a e)
    (ha : a =ᶠ[e] 𝒂) (hb : b =ᶠ[e] 𝒃)
    (hg : tag =ᶠ[e] fun x => (T.anchor x,T.place x))
    (h₀ : i=0 → ¬ Tendsto T.anchor m l → Tendsto (T.margin 0) e (𝓝 0)) :
    P.Launch Z E G i v a b tag e := by
  rcases m.eq_or_neBot with hm|hm
  · exact Launch.empty (bot_unique (he.base.trans_eq hm))
  have hD : (discs m (T.heightPow k)).NeBot :=
    (discs.select (s:=0) (.of_forall fun _ => by simp [heightPow])).neBot
  obtain ⟨hpk,d,r,s,hd,hdk,hs',hsk,hpin,hret⟩ := h
  rw [show p+2=p+1+1 by ring] at hpin hret
  have hp' := hp.trans (lt_add_one p).le
  have hA' := hc.fixed.pos.le.trans hA
  have hi : 𝒆 ≤ e := inf_le_left
  have he₁ : Carries T A (p+1) i 𝒆 := fun _ hx => hi.trans (he _ hx)
  have he₂ : Carries T A (p+1) (prev i) 𝒆 := fun _ hx => hi.trans (he' _ hx)
  have hstroke := ht.stroke ho hpin hw hc hA' hp' hpk hd hdk he₁ he₂ (ha.filter_mono hi) (hb.filter_mono hi) v
  have hr := hret ((ht.sweep v).lower hs' hsk) (discs.base.eventually hw)
  refine hstroke.launch hs hv hR (ht.width_at hc hA hp' he ha hh) hu ?_ hg hr
    (ht.carries hc hA' hp' hpk he) (ht.carries hc hA' hp' hpk he') h₀
  intro hi;subst i
  exact (ht.tip_move (v:=v) ho he.base hb).2.2

end Hilbert16.Flags.Layout.Profile
