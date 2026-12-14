module

public import Hilbert16.Flags.ProfileSection
public import Hilbert16.Flags.ProfileLocal

@[expose] public section

/-! A nonzero real Jacobian extends the canonical solution
and its local germ to one more scalar constraint. -/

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


open Implicit

local notation "K" => pivot L bg q D v s

theorem Section.lift (hs : P.Section L bg q u u.2 s)
    (hK : ContDiffAt ℝ 1 K (u,0)) (he : K (u,0) = 0) (hu : IsUnit (ds K (u,0))) :
    (P.step v D).Section L bg q u u.2 ((P.step v D).restore L bg q) ∧
      ∃ g : X → ℂ,g u = 0 ∧ ContinuousAt g u ∧ (∀ᶠ x in 𝓝 u,K (x,g x) = 0) ∧
        (P.step v D).restore L bg q =ᶠ[𝓝 u] fun x => s (shift v x (g x)) := by
  obtain ⟨e,he'⟩ := hu
  have hi : ((fderiv ℝ K (u,0)).comp (ContinuousLinearMap.inr ℝ X ℂ)).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofUnit e,he'⟩
  let g := hK.implicitFunction one_ne_zero hi
  have hg : g u = 0 := hK.implicitFunction_apply_self one_ne_zero hi
  have hc := (hK.contDiffAt_implicitFunction one_ne_zero hi).continuousAt
  have hk : ∀ᶠ p in 𝓝 (u,(0:ℂ)),K p = 0 ↔ p.2 = g p.1 := by
    filter_upwards [hK.eventually_apply_eq_iff_implicitFunction one_ne_zero hi] with p hp
    rw [he] at hp
    exact hp.trans eq_comm
  have ht : shift v u 0 = u := by simp [shift]
  have hs' : P.Section L bg q (shift v u 0) u.2 s := by rwa [ht]
  have hr := hs'.extend hg hc hk
  exact ⟨hr.congr hr.canonical,g,hg,hc,
    (hK.eventually_apply_implicitFunction one_ne_zero hi).mono fun _ h => h.trans he,hr.canonical⟩

end Profile
end Hilbert16.Flags.Layout
