module

public import Hilbert16.Flags.ExponentialFamilies
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! The derivatives of the complex exponential grow
proportionally to its value, including for winding inputs. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.ExpJets
variable {α E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter α} {V : α → ℝ} {x : α → E} {f g : α → E → F} {N : ℕ}

theorem congr (hf : ExpJets l V N f x) (he : ∀ᶠ a in l,f a =ᶠ[𝓝 (x a)] g a) :
    ExpJets l V N g x := by
  refine ⟨(hf.regular.and he).mono fun _ h => h.1.congr_of_eventuallyEq h.2.symm,fun k hk => ?_⟩
  exact (hf.size k hk).of_le (he.mono fun _ h => by rw [(h.iteratedFDeriv ℝ k).eq_of_nhds])

lemma derivative_exp (k : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ k Complex.exp z‖ = ‖Complex.exp z‖ * ‖iteratedFDeriv ℝ k Complex.exp 0‖ := by
  have he := iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=Complex.exp) k z 0
  have hh : (fun w : ℂ => Complex.exp (z+w)) = Complex.exp z • Complex.exp := by ext w;exact Complex.exp_add _ _
  rw [add_zero,hh,iteratedFDeriv_const_smul_apply (show ContDiffAt ℝ k Complex.exp 0 by fun_prop)] at he
  rw [← he,norm_smul]

theorem exponential {f : α → E → ℂ} (hf : ExpJets l V N f x) (hv : Tendsto V l atTop)
    (hb : ExpBound l V (fun a => Complex.exp (f a (x a)))) : ExpJets l V N (fun a w => Complex.exp (f a w)) x := by
  have he : ExpJets l V N (fun _ => Complex.exp) (fun a => f a (x a)) := by
    refine ⟨.of_forall (fun _ => by fun_prop),fun k _ => ?_⟩
    exact hb.prod (ExpBound.const hv (iteratedFDeriv ℝ k Complex.exp 0)) (.of_forall fun _ => (derivative_exp _ _).le)
  exact he.comp hf hv

end Hilbert16.Flags.ExpJets


