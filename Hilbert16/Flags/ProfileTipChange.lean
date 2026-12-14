module

public import Hilbert16.Flags.ProfileTipLink

@[expose] public section

/-! The ordinary terminal solver is constant on classes of
already solved directions near the regular base point. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}


variable {a b' c : β → ι→ℂ} {F : (ι→ℂ) →L[ℂ] ℂ}
local notation "S" => P.ordinary L bg
local notation "B" => lift y

theorem OrdinaryReady.agree_class (h : P.OrdinaryReady B)
    (ha : Tendsto a m (𝓝 B)) (hb : Tendsto b' m (𝓝 B))
    (hc : ∀ᶠ x in m,b' x-a x ∈ P.offsets) :
    S ∘ a =ᶠ[m] S ∘ b' := by
  obtain ⟨r,hr,h₁⟩ := h.unique_radius (L:=L) (bg:=bg)
  have ht := (h.analytic (L:=L) (bg:=bg)).continuousAt.tendsto.comp ha
  rw [h.value] at ht
  have hw := (ht.sub hb).norm.eventually_le_const (by simpa using hr : ‖B-B‖ < r)
  filter_upwards [ha.eventually (h.near (L:=L) (bg:=bg)),hb.eventually h₁,hc,hw] with x ha hb hc hw
  exact hb _ hw (ha.relocate (fun _ _ => rfl) hc)

theorem OrdinaryReady.stride (h : P.OrdinaryReady B)
    (hF : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (ha : Tendsto a m (𝓝 B)) (hb : Tendsto b' m (𝓝 B)) (hc : Tendsto c m (𝓝 B))
    (ho : ∀ᶠ x in m,b' x - a x ∈ (P.step v D).offsets) :
    (fun x => S (a x + F (c x - a x) • v)) =ᶠ[m] (fun x => S (b' x + F (c x - b' x) • v)) := by
  have hs {z : β → Y} (hz : Tendsto z m (𝓝 B)) :
      Tendsto (fun x => z x + F (c x - z x) • v) m (𝓝 B) := by
    simpa only [comp_apply,sub_self,map_zero,zero_smul,add_zero] using
      hz.add ((F.continuous.continuousAt.tendsto.comp (hc.sub hz)).smul_const v)
  refine h.agree_class (hs ha) (hs hb) ?_
  filter_upwards [ho] with x hx
  rw [show b' x + F (c x - b' x) • v - (a x + F (c x - a x) • v) =
    (b' x - a x) - F (b' x - a x) • v by simp only [map_sub,sub_smul];abel]
  exact hF _ hx

end Profile
end Hilbert16.Flags.Layout
