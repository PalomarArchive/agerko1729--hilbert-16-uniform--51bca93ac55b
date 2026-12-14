module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! Mixed jets on a scalar implicit graph in a moving complex
curve. All identities only need analytic germs at the sampled
points. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.ImplicitJet
abbrev V := ℂ × ℂ
variable {f g : V → ℂ} {u : ℂ → ℂ} {z : ℂ} {w : V}

def d (v : V) (f : V → ℂ) (w : V) := fderiv ℂ f w v
abbrev dx := d (1,0)
abbrev dy := d (0,1)

lemma d_analytic (ha : AnalyticAt ℂ f w) (v : V) : AnalyticAt ℂ (d v f) w :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp ha.fderiv

lemma commute (ha : AnalyticAt ℂ f w) : dy (dx f) w = dx (dy f) w := by
  have h (v s : V) : d s (d v f) w = fderiv ℂ (fderiv ℂ f) w s v := by
    exact DFunLike.congr_fun ((ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp w ha.fderiv.differentiableAt.hasFDerivAt).fderiv s
  exact (h _ _).trans ((ha.contDiffAt.isSymmSndFDerivAt_of_omega.eq _ _).trans (h _ _).symm)

def iterateD (v : V) (f : V → ℂ) : ℕ → V → ℂ
  | 0 => f
  | n+1 => d v (iterateD v f n)

def mix (f : V → ℂ) (k j : ℕ) := iterateD (1,0) (iterateD (0,1) f j) k

lemma iterate_analytic (ha : AnalyticAt ℂ f w) (v : V) (n : ℕ) : AnalyticAt ℂ (iterateD v f n) w := by
  induction n with
  | zero => exact ha
  | succ k ih => exact d_analytic ih v

lemma analytic (ha : AnalyticAt ℂ f w) (k j : ℕ) : AnalyticAt ℂ (mix f k j) w :=
  iterate_analytic (iterate_analytic ha _ j) _ k

lemma dy_mix (ha : AnalyticAt ℂ f w) (k j : ℕ) : dy (mix f k j) w = mix f k (j+1) w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    have he : dy (mix f k j) =ᶠ[𝓝 w] mix f k (j+1) := ha.eventually_analyticAt.mono fun _ h => ih h
    exact (commute (analytic ha k j)).trans (DFunLike.congr_fun he.fderiv_eq _)

def read (f : V → ℂ) (u : ℂ → ℂ) (z : ℂ) := f (z,u z)

lemma read_analytic (ha : AnalyticAt ℂ f (z,u z)) (hu : AnalyticAt ℂ u z) : AnalyticAt ℂ (read f u) z :=
  ha.comp_of_eq (analyticAt_id.prod hu) rfl

lemma chain (ha : AnalyticAt ℂ f (z,u z)) (hu : AnalyticAt ℂ u z) :
    deriv (read f u) z = dx f (z,u z) + deriv u z * dy f (z,u z) := by
  have h := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq z
    ((hasDerivAt_id' z).prodMk hu.differentiableAt.hasDerivAt) rfl
  refine h.deriv.trans ?_
  rw [show ((1:ℂ),deriv u z) = (1,0) + deriv u z • (0,1) by simp,map_add,map_smul]
  rfl

theorem frozen {t : ℂ} (h : AnalyticAt ℂ f (z,t)) (k j : ℕ) :
    iteratedDeriv k (fun w => mix f 0 j (w,t)) z = mix f k j (z,t) := by
  induction k generalizing z with
  | zero => rw [iteratedDeriv_zero]
  | succ k ih =>
    have he : iteratedDeriv k (fun w => mix f 0 j (w,t)) =ᶠ[𝓝 z] read (mix f k j) (fun _ => t) :=
      (((continuousAt_id.prodMk continuousAt_const).tendsto).eventually h.eventually_analyticAt).mono fun _ hx => ih hx
    rw [iteratedDeriv_succ,he.deriv_eq,chain (analytic h k j) analyticAt_const,deriv_const,zero_mul,add_zero]
    rfl

theorem step (ha : AnalyticAt ℂ f (z,u z)) (hu : AnalyticAt ℂ u z) (k j n : ℕ) :
    iteratedDeriv (n+1) (read (mix f k j) u) z =
      iteratedDeriv n (read (mix f (k+1) j) u) z +
        ∑ a ∈ Finset.range (n+1),(n.choose a : ℂ) * iteratedDeriv (a+1) u z *
          iteratedDeriv (n-a) (read (mix f k (j+1)) u) z := by
  have he : deriv (read (mix f k j) u) =ᶠ[𝓝 z]
      read (mix f (k+1) j) u + deriv u * read (mix f k (j+1)) u := by
    filter_upwards [(continuousAt_id.prodMk hu.continuousAt).tendsto.eventually ha.eventually_analyticAt,
      hu.eventually_analyticAt] with x ha hu
    change AnalyticAt ℂ f (x,u x) at ha
    rw [chain (analytic ha k j) hu,dy_mix ha]
    rfl
  have hx := read_analytic (analytic ha (k+1) j) hu
  have hy := read_analytic (analytic ha k (j+1)) hu
  rw [iteratedDeriv_succ',he.iteratedDeriv_eq,iteratedDeriv_add hx.contDiffAt (hu.deriv.mul hy).contDiffAt,
    iteratedDeriv_mul hu.deriv.contDiffAt hy.contDiffAt]
  simp only [iteratedDeriv_succ']

end Hilbert16.Flags.ImplicitJet
