module

public import Hilbert16.Flags.SeamContact

@[expose] public section

/-! Interpolate an arbitrary value close to the seam jet.
The spare two Gaussian coefficients can be adjusted
without changing the prescribed lower derivatives. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
namespace Deck
variable {φ ψ ξ : ℂ → ι → ℂ} {z : ℂ} {a : ℝ} {d k : ℕ}


def request (d : ℕ) (φ : ℂ → Y) (z : ℂ) (b : Y) : Gaussian.Request ι d :=
  { ask d φ z with target := b }

variable {b : ι→ℂ} {C : ℝ}
local notation "Q" => request d φ z b

theorem request_close (ha : AnalyticAt ℂ φ z.re) (hr : ∀ᶠ t : ℝ in 𝓝 z.re,lift (retract (φ t)) = φ t)
    (hc : ‖b-predict d φ z‖ ≤ C*|z.im|^(d+3)) : (Q).close C := by
  change ‖b-(ask d φ z).taylor‖ ≤ _
  rwa [ask_exact _ _ _ ha hr]

theorem request_contact (ha : AnalyticAt ℂ φ z.re) (hr : ∀ᶠ t : ℝ in 𝓝 z.re,lift (retract (φ t)) = φ t) :
    Contact d ((Q).path y 1 0) φ z.re := by
  refine ⟨(Q).analytic _ _ _ _,ha,fun j hj => ?_⟩
  cases j with
  | zero =>
    rw [iteratedDeriv_zero,iteratedDeriv_zero]
    exact ((Q).first _ _).trans hr.self_of_nhds
  | succ k =>
    rw [Gaussian.Request.complexJet]
    exact ((Q).jet y 1 one_ne_zero ⟨k,hj⟩).trans (living_jet ha hr _)

def predictFrom (k : ℕ) (φ g : ℂ → Y) (z : ℂ) := g z+(predict k φ z-predict k g z)

theorem Contact.hit (h : Contact d φ ψ z.re) (hd : k+2 ≤ d) : predictFrom k φ ψ z = ψ z := by
  rw [predictFrom,h.forecast hd,sub_self,add_zero]

theorem request_restored (ha : AnalyticAt ℂ φ z.re) (hr : ∀ᶠ t : ℝ in 𝓝 z.re,lift (retract (φ t)) = φ t)
    (hc : ‖b-predict d φ z‖ ≤ C*|z.im|^(d+3)) (hd : k+2 ≤ d)
    {H : ℂ × (ι→ℂ) → (ι→ℂ)} (hH : AnalyticAt ℂ H ((z.re:ℂ),φ z.re))
    (he : ∀ᶠ t : ℝ in 𝓝 z.re,H (t,φ t) = φ t) :
    let U := (Q).path y 1 0
    let R := fun t => H (t,U t)
    Contact d R φ z.re ∧ predictFrom k R U z = b := by
  have h := request_contact (y:=y) (d:=d) (b:=b) ha hr
  have hu := h.through hH
  have ht := hu.trans (.axis hu.right ha he)
  exact ⟨ht,((ht.trans h.symm).hit hd).trans ((Q).hits _ _ one_ne_zero (request_close ha hr hc))⟩

end Deck

end Hilbert16.Flags.Layout
