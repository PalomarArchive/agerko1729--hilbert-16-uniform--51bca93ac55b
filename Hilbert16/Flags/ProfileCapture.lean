module

public import Hilbert16.Flags.ProfileLift

@[expose] public section

/-! Separation on a prescribed ordinary neighbourhood. The
centre may vary independently of the latent offsets. -/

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


variable {r R : ℝ}
local notation "𝓡" => P.restore L bg q

structure Capture (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (q : ℕ) (u : X) (r : ℝ) : Prop where
  continuous : ContinuousAt (P.restore L bg q) u
  near : ∀ᶠ x in 𝓝 u,P.Root L bg q x (P.restore L bg q x)
  unique : ∀ᶠ x in 𝓝 u,∀ a,‖a-x.2‖ ≤ r → P.Root L bg q x a → a = P.restore L bg q x

theorem Capture.here (h : P.Capture L bg q u r) : P.Root L bg q u (𝓡 u) := h.near.self_of_nhds

theorem capture_of_bound (hs : ContinuousAt s u) (hd : ‖s u-u.2‖ < r)
    (hr : ∀ᶠ x in 𝓝 u,P.Root L bg q x (s x))
    (he : ∀ᶠ x in 𝓝 u,∀ a,‖a-x.2‖ ≤ r → P.Root L bg q x a → a = s x) :
    𝓡 =ᶠ[𝓝 u] s ∧ P.Capture L bg q u r := by
  have hh : 𝓡 =ᶠ[𝓝 u] s := by
    filter_upwards [hr,he,(hs.sub continuousAt_snd).norm.tendsto.eventually_le_const hd] with x hx h₁ h₂
    exact hx.restore_eq fun a ha => h₁ a (ha.trans h₂)
  exact ⟨hh,hs.congr_of_eventuallyEq hh,(hh.and hr).mono fun x h => by rw [h.1];exact h.2,
    (hh.and he).mono fun x h => by rw [h.1];exact h.2⟩

theorem Capture.empty : (Profile.empty : Profile n ι).Capture L bg q u r := by
  have hu := Section.empty (L:=L) (bg:=bg) (q:=q) (u:=u)
  have ht := hu.congr hu.canonical
  refine ⟨ht.continuous,ht.near,?_⟩
  filter_upwards [hu.canonical] with x he a _ ha
  exact (sub_eq_zero.mp ha.1).trans he.symm

theorem Capture.graph (h : P.Capture L bg q u r) (hd : ‖𝓡 u-u.2‖ < r) :
    P.Section L bg q u (𝓡 u) 𝓡 := by
  refine ⟨rfl,h.continuous,?_⟩
  have hc : Continuous (fun p : X × Y => ‖p.2-p.1.2‖) := by fun_prop
  filter_upwards [continuousAt_fst.tendsto.eventually (h.unique.and h.near),
    hc.continuousAt.tendsto.eventually_le_const hd] with a ha he
  exact ⟨ha.1 _ he,fun ht => ht.symm ▸ ha.2⟩

end Profile
end Hilbert16.Flags.Layout
