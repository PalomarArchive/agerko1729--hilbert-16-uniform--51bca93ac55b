module

public import Hilbert16.Flags.SeamRequest
public import Hilbert16.Flags.IntermediateTrace

@[expose] public section

/-! Small trial residuals from the transition estimates
on a path with prescribed contact with an exact real solution. -/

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


open DiscEstimate
variable {b : ℂ} {ε : ℝ}

theorem Contact.residual (h : Contact k φ ψ z.re) {H : ℂ × (ι→ℂ) → ℂ}
    (ha : AnalyticAt ℂ H ((z.re:ℂ),ψ z.re))
    (he : ∀ᶠ t : ℝ in 𝓝 z.re,H (t,ψ t) = 0)
    (ht : TinySpan (fun t => H (t,φ t)) b d ε z) (hd : d ≤ k+1) :
    ‖b‖ ≤ ε*|z.im|^d := by
  have hg : AnalyticAt ℂ (fun t => H (t,ψ t)) (z.re:ℂ) := ha.comp_of_eq (analyticAt_id.prod h.right) rfl
  have hc (j) (hj : j<d) : iteratedDeriv j (fun t => H (t,φ t)) (z.re:ℂ) = 0 := by
    rw [h.scalar ha (by omega : j ≤ k)]
    have hr : (fun t => H (t,ψ t)) ∘ Complex.ofReal =ᶠ[𝓝 z.re] 0 := he
    have hu := hr.iteratedDeriv_eq (n:=j)
    rw [iteratedDeriv_line (s:=Complex.ofReal) (e:=1) (fun _ => Complex.ofRealCLM.hasDerivAt) hg,
      one_pow,one_mul] at hu
    simpa using hu
  have hz : poly (fun t => H (t,φ t)) z.re d z = 0 := by
    exact Finset.sum_eq_zero fun j hj => by rw [hc j (Finset.mem_range.mp hj),zero_div,mul_zero]
  simpa only [hz,sub_zero] using ht.taylor

theorem TinySpan.transfer {F G : ℂ → ℂ} (ht : TinySpan F b d ε z) (hg : AnalyticAt ℂ G z.re)
    (he : F ∘ Complex.ofReal =ᶠ[𝓝 z.re] G ∘ Complex.ofReal) : TinySpan G b d ε z := by
  have hu (j : ℕ) : iteratedDeriv j F (z.re:ℂ) = iteratedDeriv j G (z.re:ℂ) := by
    have hh := he.iteratedDeriv_eq (n:=j)
    rw [iteratedDeriv_line (s:=Complex.ofReal) (e:=1) (fun _ => Complex.ofRealCLM.hasDerivAt) ht.analytic,
      iteratedDeriv_line (s:=Complex.ofReal) (e:=1) (fun _ => Complex.ofRealCLM.hasDerivAt) hg,one_pow,one_mul,one_mul] at hh
    exact hh
  exact ⟨hg,fun j hj => by rw [← hu];exact ht.coeff j hj,by simpa only [poly,hu] using ht.taylor⟩

end Deck

end Hilbert16.Flags.Layout
