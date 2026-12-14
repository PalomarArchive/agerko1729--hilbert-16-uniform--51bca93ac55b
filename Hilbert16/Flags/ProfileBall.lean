module

public import Hilbert16.Flags.ProfileUnique

@[expose] public section

/-! Contraction on the last scalar disc gives a joint
uniqueness estimate for a whole family of varying inputs. -/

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
variable {r R S : ℝ} {g : Point n (ι→ℂ) → ℂ}
local notation "𝓡" => P.restore L bg q
local notation "𝓚" => pivot L bg q D v 𝓡

theorem Capture.ball {F : Y →L[ℂ] ℂ} {c : ℂ}
    (hf : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (hr : ‖F‖*r ≤ R) (hs : r+R*‖v‖ ≤ S)
    (hc : ∀ t,‖t‖ ≤ R → P.Capture L bg q (shift v u t) S ∧ ContinuousAt 𝓚 (u,t))
    (hb : ‖c‖ ≤ R) (hz : 𝓚 (u,c) = 0) (he : ∀ t,‖t‖ ≤ R → 𝓚 (u,t) = 0 → t = c)
    (hk : ContDiffAt ℝ 1 𝓚 (u,c)) (hi : IsUnit (ds 𝓚 (u,c)))
    (hd : ‖𝓡 (shift v u c)-u.2‖ < r) :
    (P.step v D).restore L bg q u = 𝓡 (shift v u c) ∧ (P.step v D).Capture L bg q u r := by
  obtain ⟨e,he'⟩ := hi
  have hu : ((fderiv ℝ 𝓚 (u,c)).comp (ContinuousLinearMap.inr ℝ X ℂ)).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofUnit e,he'⟩
  let g := hk.implicitFunction one_ne_zero hu
  have hg : g u = c := hk.implicitFunction_apply_self one_ne_zero hu
  have ht : ∀ᶠ x in 𝓝 u,∀ t ∈ Metric.closedBall (0:ℂ) R,𝓚 (x,t) = 0 → t = g x := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro t ht
    rw [mem_closedBall_zero_iff] at ht
    by_cases h : t = c
    · subst t
      filter_upwards [hk.eventually_apply_eq_iff_implicitFunction one_ne_zero hu] with a ha h
      exact (ha.mp (h.trans hz.symm)).symm
    filter_upwards [(hc t ht).2.tendsto.eventually_ne (mt (he t ht) h)] with a ha h₀
    exact (ha h₀).elim
  obtain ⟨he₁,he₂⟩ := Capture.install (g:=g) hf hr hs (fun t ht => (hc t ht).1)
    (ht.mono fun _ ht t ha => ht t (mem_closedBall_zero_iff.mpr ha))
    (hk.contDiffAt_implicitFunction one_ne_zero hu).continuousAt (by rwa [hg])
    ((hk.eventually_apply_implicitFunction one_ne_zero hu).mono fun _ he => he.trans hz) (by rwa [hg])
  exact ⟨by simpa only [hg] using he₁.eq_of_nhds,he₂⟩

end Profile
end Hilbert16.Flags.Layout
