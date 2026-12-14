module

public import Hilbert16.Flags.FibreLanding
public import Hilbert16.Flags.Intrinsic.DeckBroad

@[expose] public section

/-! Comparing a free family of targets with moving trajectories.
Each fixed delay and each sufficiently small margin is allowed. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck RealProfile
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {μ : Filter γ}
    {n d k r : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {y : ι→ℝ}
    {P : Profile n ι} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {φ : γ→ℂ→ι→ℂ} {g : α→ℂ × (ι→ℂ)→ι→ℂ}
    {X : L.TargetFamily μ B («Y»:=ι→ℂ)} {a : α} {i : Fin (n+1)}
local notation "Y" => (ι→ℂ)
local notation "z" => TargetFamily.place X
local notation "θ" => TargetFamily.anchor X
local notation "u" => Complex.re ∘ z
local notation "w" => TargetFamily.ord X

variable {A p R₀ U q δ η : ℝ} {τ : γ→β × ℂ} {drift : Option ℝ} {T : L.Moving m A R₀ U q drift}
    {Z : ℕ→β × ℂ→Point n (ι→ℂ)} {b : (ι→ℂ)→ι→ℂ} {s : Filter γ} {t : ℕ}


def bottom (X : L.TargetFamily μ B («Y»:=Y)) (bg : Fin (n+1)→Y→ℂ) (b : Y→Y) (x : γ) :=
  L.jointPoint bg (X.anchor x) (X.place x,b (X.ord x))

structure Embeds (P : Profile n ι) (bg : Fin (n+1)→Y→ℂ) (X : L.TargetFamily μ B («Y»:=Y))
    (b : Y→Y) (p : ℝ) (T : L.Moving m A R₀ U q drift) (Z : ℕ→β × ℂ→Point n Y) (τ : γ→β × ℂ) : Prop where
  place : Prod.snd ∘ τ = X.place
  same : T.a ∘ Prod.fst ∘ τ =ᶠ[μ] X.anchor
  terminal : Z 0 ∘ τ =ᶠ[μ] bottom X bg b
  row : ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),Z (i.val+1) ∘ τ =ᶠ[X.part A p i δ] P.regained bg X i
  active : ∀ {δ η:ℝ},0 ≤ δ → δ < η → η ≤ 1 → ∀ i t,Tendsto τ (X.part A p i δ) (T.points t (T.active i η))

variable (h : Embeds P bg X b p T Z τ)
include h

lemma Embeds.carries (hs : Carries X A p i s) (hη : η ∈ Ioc (0:ℝ) 1) (t : ℕ) :
    Tendsto τ s (T.points t (T.active i η)) :=
  (h.active (half_pos hη.1).le (half_lt_self hη.1) hη.2 i t).mono_left (hs _ (half_pos hη.1))

lemma Embeds.upper (hs : Carries X A p i s) :
    Z (i.val+1) ∘ τ =ᶠ[s] P.regained bg X i := hs.apply (h.row i)

lemma Embeds.lower (hi : i ≠ 0) (hs : Carries X A p (prev i) s) :
    Z i.val ∘ τ =ᶠ[s] P.regained bg X (prev i) := by
  have hu : i.val=(prev i).val+1 := by
    have hz : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi
    change _ = i.val-1+1;omega
  rw [hu]
  exact h.upper hs

theorem Embeds.flank (hi : i ≠ 0) (hs : Carries X A p i s) (hs' : Carries X A p (prev i) s) (t : ℕ) :
    Tendsto τ s (T.flank i t) := by
  rintro V ⟨ε,he,hV⟩
  let η := min 1 ε
  have hη : η ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos he,min_le_left ..⟩
  have h₁ := (h.carries hs hη t).mono_right (T.active_zone _ _ _)
  have h₂ := h.carries hs' hη t
  change ∀ᶠ x in s,τ x ∈ V
  filter_upwards [h₁.eventually hV,h₁.eventually (T.here _ _),h₂.eventually (T.here _ _)] with x hx h₁ h₂
  apply hx
  refine (lt_of_not_ge fun hm => ?_).trans_le (min_le_right 1 ε)
  exact h₂.1.2 i (prev_lt hi) (((T.D (τ x).1).core_iff hη).mpr ⟨(T.D (τ x).1).zone_sector _ h₁.1,hm⟩)

lemma Embeds.slow_flank (hs : Carries X A p 0 s) (hm : Tendsto (X.margin 0) s (𝓝 0)) (t : ℕ) :
    Tendsto τ s (T.flank 0 t) := by
  have he : (fun x => (T.D (τ x).1).margin 0 (τ x).2) =ᶠ[s] X.margin 0 := by
    filter_upwards [h.same.filter_mono hs.base] with x hx
    have hz : (τ x).2=X.place x := congrFun h.place x
    change T.a (τ x).1=X.anchor x at hx
    unfold TestPath.margin TargetFamily.margin Layout.cosine
    rw [hz,hx,L.zero_rate_eq _ _ (X.background x),L.free_path_independent _ _ (X.background x) _ L.zero_free]
  rintro V ⟨δ,hd,hV⟩
  have ha := (h.carries hs ⟨one_pos,le_rfl⟩ t).mono_right (T.active_zone _ _ _)
  change ∀ᶠ x in s,τ x ∈ V
  filter_upwards [ha.eventually hV,(hm.congr' he.symm).eventually_lt_const hd] with x hx hu
  exact hx hu

lemma Embeds.cross (hs : Carries X A p i s) (hs' : Carries X A p (prev i) s)
    (hm : i=0 → Tendsto (X.margin 0) s (𝓝 0)) (t : ℕ) : Tendsto τ s (T.flank i t) := by
  by_cases hi : i=0
  · subst i;exact h.slow_flank hs (hm rfl) t
  exact h.flank hi hs hs' t

end Hilbert16.Flags.Layout.Profile

