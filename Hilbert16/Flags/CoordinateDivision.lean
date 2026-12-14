module

public import Hilbert16.Weierstrass.Lift
public import Hilbert16.Flags.AnalyticRead

@[expose] public section

/-! Exact Taylor division by a power of one small coordinate. -/

noncomputable section
open Filter Function Set Topology
open scoped Classical
namespace Hilbert16.Weierstrass
open BoundedContinuousFunction

theorem split_coefficients (n : ℕ) (b : B) :
    b = (∑ k : Fin n, b k.val • basisVector k.val) + shift n (drop n b) := by
  ext i
  change b i = (evalCLM ℝ i : B →L[ℝ] ℝ) ((∑ k : Fin n, b k.val • basisVector k.val) + shift n (drop n b))
  rw [map_add,map_sum]
  simp only [map_smul,smul_eq_mul]
  change b i = (∑ k : Fin n, b k.val * basisVector k.val i) + shift n (drop n b) i
  by_cases hi : i < n
  · rw [Finset.sum_eq_single (⟨i,hi⟩ : Fin n)]
    · simp [hi.not_ge]
    · intro k _ hk
      have he : i ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [he]
    · simp
  rw [Finset.sum_eq_zero]
  · simp [le_of_not_gt hi]
  intro k _
  have h : i ≠ k.val := fun h => hi (h.symm ▸ k.isLt)
  simp [h]

theorem coordinate_division {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} {a : E} (hf : AnalyticAt ℝ f (a,0)) (n : ℕ) :
    ∃ (L : Fin n → E → ℝ) (R : E × ℝ → ℝ), (∀ k, AnalyticAt ℝ (L k) a) ∧
      AnalyticAt ℝ R (a,0) ∧ ∀ᶠ z in 𝓝 (a,0),
        f z = (∑ k : Fin n, z.2^k.val * L k z.1) + z.2^n * R z := by
  obtain ⟨r,b,_,hb,he⟩ := exists_lift hf
  let L := fun (k : Fin n) y => b y k.val / r^k.val
  let R := fun z : E × ℝ => ev (z.2/r) (drop n (b z.1)) / r^n
  have hv : AnalyticAt ℝ (fun z : E × ℝ => z.2 / r) (a,0) := analyticAt_snd.div_const
  have hu := ((drop n).analyticAt _).comp (hb.comp (f := Prod.fst) (x := (a,(0:ℝ))) analyticAt_fst)
  refine ⟨L,R,fun k => (((evalCLM ℝ k.val : B →L[ℝ] ℝ).analyticAt _).comp hb).div_const,
    ((analyticAt_ev (drop n (b a))).comp_of_eq (hv.prod hu) (by simp)).div_const,?_⟩
  have ht : Tendsto (fun z : E × ℝ => z.2 / r) (𝓝 (a,0)) (𝓝 0) := by
    simpa using hv.continuousAt.tendsto
  filter_upwards [he,ht.eventually eventually_ev] with z he hv
  rw [he,split_coefficients n (b z.1),map_add,map_sum,hv.1]
  simp only [map_smul,hv.2,smul_eq_mul,div_pow,L,R]
  congr 1
  · exact Finset.sum_congr rfl (fun _ _ => by ring)
  ring

end Hilbert16.Weierstrass

namespace Hilbert16.Flags.Generated
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] (i : I)

abbrev Others := {j : I // j ≠ i}

def remove (z : Space E I ℝ) : Space E (Others i) ℝ := (z.1,fun j => z.2 j.val)

def insertVar (z : Space E (Others i) ℝ × ℝ) : Space E I ℝ :=
  (z.1.1,fun j => if h : j = i then z.2 else z.1.2 ⟨j,h⟩)

theorem analytic_insert (x : Space E (Others i) ℝ × ℝ) : AnalyticAt ℝ (insertVar i) x := by
  refine (analyticAt_fst.comp analyticAt_fst).prod (AnalyticAt.pi fun j => ?_)
  by_cases h : j = i
  · simp only [dite_eq_left h]
    exact analyticAt_snd
  simp only [dite_eq_right h]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Others i => ℝ) ⟨j,h⟩).analyticAt _).comp
    (analyticAt_snd.comp analyticAt_fst)

theorem divide {F : Space E I ℝ → ℝ} {b : E} (hf : AnalyticAt ℝ F (b,0)) (m : ℕ) :
    ∃ (L : Fin m → Space E (Others i) ℝ → ℝ) (R : Space E I ℝ → ℝ),
      (∀ k, AnalyticAt ℝ (L k) (b,0)) ∧ AnalyticAt ℝ R (b,0) ∧ ∀ᶠ z in 𝓝 (b,0),
        F z = (∑ k : Fin m, (z.2 i)^k.val * L k (remove i z)) + (z.2 i)^m * R z := by
  have h : AnalyticAt ℝ (F ∘ insertVar i) ((b,0),0) :=
    hf.comp_of_eq (analytic_insert i _) (by ext <;> simp [insertVar])
  obtain ⟨L,R,hL,hR,he⟩ := Weierstrass.coordinate_division h m
  let U := fun z : Space E I ℝ => (remove i z,z.2 i)
  have hp (j : I) : AnalyticAt ℝ (fun z : Space E I ℝ => z.2 j) (b,0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j).analyticAt _).comp analyticAt_snd
  have hu : AnalyticAt ℝ U (b,0) :=
    (analyticAt_fst.prod (AnalyticAt.pi fun j : Others i => hp j.val)).prod (hp i)
  have hi (z : Space E I ℝ) : insertVar i (U z) = z := by
    ext j
    · rfl
    simp only [insertVar,U,remove]
    split <;> simp_all
  refine ⟨L,R ∘ U,hL,hR.comp_of_eq hu rfl,?_⟩
  filter_upwards [hu.continuousAt.eventually he] with z hz
  rw [Function.comp_apply,hi] at hz
  exact hz

end Hilbert16.Flags.Generated
