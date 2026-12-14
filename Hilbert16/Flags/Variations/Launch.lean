module

public import Hilbert16.Flags.Variations.Walk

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

def sweptTag (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1)→Y→ℂ) (i : Fin (n+1)) (v : Y)
    (w : Ω) (t : ℂ) : Ω :=
  ⟨P.arc L bg i v w.before t,P.swing L bg i v w.after t,w.tag⟩

structure Launch (P : Profile n ι) (Z : Set (Deck.SampleSet L bg y)) (E : Set (TestPath.FixedSet L bg y))
    (G : Set (L.RaySet bg y)) (i : Fin (n+1)) (v : Y) (a b : β→X) (tag : β→α × ℂ) (e : Filter β) : Prop where
  walk : ∀ᶠ x in eligible i a e,P.Walk L bg i v (a x) (b x)
  terminal : i=0 → Tendsto (Prod.snd ∘ b) e (𝓝 (lift y))
  pool : Tendsto (fun x => P.sweptTag L bg i v ⟨a x.1,b x.1,tag x.1⟩ x.2)
    (discs (eligible i a e) (radiusAt i ∘ a)) ((Outward.together Z E G).pool i)
  pairs : ∀ s : Filter (β × ℂ),s ≤ discs (eligible i a e) (radiusAt i ∘ a) →
    let u := uncurry (fun x => P.arc L bg i v (a x))
    let w := uncurry (fun x => P.swing L bg i v (b x))
    Tendsto (height i ∘ u) s atTop → ∀ side,L.SingleBorder y bg i side (map u s) →
      PairsAt (Outward.triple Z E G) i u w s

theorem Launch.mono (h : P.Launch Z E G i v a b tag e) {s : Filter β} (hs : s ≤ e) :
    P.Launch Z E G i v a b tag s := by
  have ht : eligible i a s ≤ 𝒆 := inf_le_inf_right _ hs
  have he := discs.mono_base (r:=radiusAt i ∘ a) ht
  exact ⟨h.walk.filter_mono ht,fun hi => (h.terminal hi).mono_left hs,h.pool.mono_left he,
    fun t h' => h.pairs t (h'.trans he)⟩

omit [l.NeBot] in
lemma sweep_margin (T : L.TargetFamily m B («Y»:=Y)) (v : Y) (h : β→ℝ) :
    (T.sweep bg v h).margin 0 = T.margin 0 ∘ Prod.fst := by
  funext x
  unfold TargetFamily.margin
  change L.rate (T.anchor x.1) ((T.sweep bg v h).background x) 0 (T.place x.1).re *
    Real.cos (L.path (T.anchor x.1) ((T.sweep bg v h).background x) 0 (T.place x.1)).im = _
  rw [T.sweep_rate,L.free_path_independent _ _ (T.background x.1) _ L.zero_free]
  rfl

omit [l.NeBot] [Fintype ι] in
lemma shorten_discs {u w : β→ℝ} (h : ∀ᶠ x in e,u x ≤ w x) : discs e u ≤ discs e w := by
  intro s hs
  exact discs.every.mpr ((h.and (discs.every.mp hs)).mono fun _ hh t ht => hh.2 t (ht.trans hh.1))

theorem Stroke.launch (h : P.Stroke bg y T i v k a b 𝒆)
    (hs : P.Safety R) (hv : P.Limited R v) (hR : (𝓡).Fewer R)
    (hr : ∀ᶠ x in 𝒆,radiusAt i (a x) ≤ T.heightPow k x) (ht : Tendsto 𝓦 e atTop)
    (h₀ : i=0 → Tendsto (Prod.snd ∘ b) e (𝓝 (lift y)))
    (hg : tag =ᶠ[e] fun x => (T.anchor x,T.place x))
    (hret : P.Returned bg S y A p Z E G)
    (h₁ : Carries S A p i 𝒦) (h₂ : Carries S A p (prev i) 𝒦)
    (h₃ : i=0 → ¬ Tendsto T.anchor m l → Tendsto (T.margin 0) e (𝓝 0)) :
    P.Launch Z E G i v a b tag e := by
  have he : 𝒆 ≤ e := inf_le_left
  have he' := discs.mono_base (r:=T.heightPow k) he
  have hsh := shorten_discs hr
  have hd : 𝓜 ≤ 𝒦 := hsh.trans he'
  obtain ⟨ξ,hξ,hξ'⟩ := hret.sight (fun _ hδ => he'.trans (h₁ _ hδ))
  have hh : Seen R i (P.regained bg S i) (S).place (discs 𝒆 (T.heightPow k)) := ⟨ξ,hR.1 _ hξ,hξ'⟩
  have hb := (hh.congr h.before.symm).lipschitz hs hv h.upper h.start
  have hU {s : Filter (β × ℂ)} (hs : s ≤ 𝓜) : Carries S A p i (map id s) := by
    rw [map_id];exact fun _ hδ => (hs.trans hd).trans (h₁ _ hδ)
  have hV {s : Filter (β × ℂ)} (hs : s ≤ 𝓜) : Carries S A p (prev i) (map id s) := by
    rw [map_id];exact fun _ hδ => (hs.trans hd).trans (h₂ _ hδ)
  have hW {s : Filter (β × ℂ)} (hs : s ≤ 𝓜) (hi : i=0)
      (hn : ¬ Tendsto (S).anchor (discs m (T.heightPow k)) l) : Tendsto ((S).margin 0 ∘ id) s (𝓝 0) := by
    rw [sweep_margin,comp_id]
    exact (h₃ hi (fun h => hn (h.comp discs.base))).comp (discs.base.mono_left (hs.trans hd))
  refine ⟨h.walk hr (ht.mono_left he) hb,h₀,?_,fun s hs ht side hc => ?_⟩
  · exact hret.pool_map (hU le_rfl) (hV le_rfl) (hW le_rfl)
      (h.before.filter_mono hsh) (h.after.filter_mono hsh) ((discs.base.mono_left hd).eventually hg)
  exact hret.pairs_map (hU hs) (hV hs) (hW hs)
    (h.before.filter_mono (hs.trans hsh)) (h.after.filter_mono (hs.trans hsh)) ht hc

end Hilbert16.Flags.Layout.Profile
