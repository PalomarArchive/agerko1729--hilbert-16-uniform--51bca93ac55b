module

public import Hilbert16.Flags.Variations.GridMove

@[expose] public section

/-! The true section on a lifted target agrees with the arc
through either end of the original edge. -/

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

structure Stroke (P : Profile n ι) (bg : Fin (n+1)→Y→ℂ) (y : ι→ℝ)
    (T : L.TargetFamily m B («Y»:=Y)) (i : Fin (n+1)) (v : Y) (k : ℕ)
    (a b : β → X) (e : Filter β) : Prop where
  start : (fun x => P.arc L bg i v (a x) 0) =ᶠ[e] a
  start' : (fun x => P.swing L bg i v (b x) 0) =ᶠ[e] b
  before : uncurry (fun x => P.arc L bg i v (a x)) =ᶠ[discs e (T.heightPow k)]
    P.regained bg (T.sweep bg v (T.heightPow k)) i
  after : uncurry (fun x => P.swing L bg i v (b x)) =ᶠ[discs e (T.heightPow k)]
    P.lowerAt bg (T.sweep bg v (T.heightPow k)) i
  upper : P.Captured L bg i v a (discs e (T.heightPow k))
  lower : i ≠ 0 → P.Captured L bg (prev i) v b (discs e (T.heightPow k))
  terminal : i = 0 → Tendsto (Prod.snd ∘ b) e (𝓝 (lift y))

theorem Landing.stroke [l.NeBot] (ht : P.Landing bg y T φ k) (ho : P.OrdinaryReady (lift y))
    (h : P.PinAccuracy L bg y B A (p+1) d W r (r+1)) (hw : ∀ᶠ x in m,T.anchor x ∈ W)
    (hc : L.FreezeContext M y bg) (hA : 0≤A) (hp : 2 ≤ p) (hs : p ≤ (k:ℝ)) (hd : 0<d) (hdk : d≤k)
    (he : Carries T A p i e) (he' : Carries T A p (prev i) e)
    (ha : a =ᶠ[e] 𝒂) (hb : b =ᶠ[e] 𝒃) (v : Y) : P.Stroke bg y T i v k a b e := by
  obtain ⟨ht₀,hu,hh⟩ := Grid.arc_move (h.grid hc hA hp hs hd hdk ht hw he v) ha
  by_cases hi : i=0
  · subst i
    obtain ⟨ht₁,hv,hy⟩ := ht.tip_move (v:=v) ho he.base hb
    exact ⟨ht₀,by simpa only [swing,↓reduceIte] using ht₁,hu,by simpa only [swing,↓reduceIte] using hv,
      hh,fun h => (h rfl).elim,fun _ => hy⟩
  simp only [lowerAt,ite_eq_right hi] at hb
  obtain ⟨ht₁,hv,hy⟩ := Grid.arc_move (h.grid hc hA hp hs hd hdk ht hw he' v) hb
  exact ⟨ht₀,by simpa only [swing,ite_eq_right hi] using ht₁,hu,by simpa only [swing,lowerAt,ite_eq_right hi] using hv,
    hh,fun _ => hy,fun h => (hi h).elim⟩

theorem Seen.lipschitz {x : β × ℂ → ℂ} {K : β → ℝ} (hz : Seen R i (uncurry 𝒢) x (discs e K))
    (hs : P.Safety R) (hv : P.Limited R v) (ha : P.Captured L bg i v a (discs e K))
    (hi : (fun x => 𝒢 x 0) =ᶠ[e] a) :
    ∃ C ≥ (0:ℝ),∀ᶠ x in discs e K,‖(𝒢 x.1 x.2).2-(a x.1).2‖ ≤ C*‖x.2‖ := by
  obtain ⟨⟨H,hH⟩,hg,c,hc,hu⟩ := hz.inspect hs hv
  have h := ha.lipschitz (ha.healthy hH hg) hH hg hc hu
  refine ⟨2*(c+1),by positivity,discs.every.mpr ?_⟩
  filter_upwards [h,hi] with x hx hi u hu
  have hw := hx 0 u (by rw [norm_zero];exact (norm_nonneg _).trans hu) hu
  simpa only [hi,sub_zero] using hw

end Hilbert16.Flags.Layout.Profile
