module

public import Hilbert16.Flags.PhysicalJets
public import Hilbert16.Flags.Complexify
public import Hilbert16.Flags.AnalyticRead

@[expose] public section

/-! A bounded input has a complex representative stable under displacement. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y E I : Type} {B : Box} {D : System α} (G : StateGraph D B)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (ξ : B.Y → Y) (bg : Fin (D.n+1) → Y → ℂ) (τ : B.X × B.Y → B.Y)

def Prepared (f : B.Scalar) (c : ℝ) := ∃ F g, D.M.StrongValue bg (ξ B.b) F g ∧
  F ∘ G.pointAt ξ τ =ᶠ[B.nearby] Complex.ofReal ∘ f ∧ g (ξ B.b) = c

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def PreparedMap (f : B.X × B.Y → E) (c : E) :=
  ∀ p : E →L[ℝ] ℝ, G.Prepared ξ bg τ (p ∘ f) (p c)

variable {G ξ bg τ} {f g : B.Scalar} {c : ℝ}

lemma Prepared.congr (hf : G.Prepared ξ bg τ f c) (he : f =ᶠ[B.nearby] g) : G.Prepared ξ bg τ g c := by
  obtain ⟨F,t,ht,he',hc⟩ := hf
  exact ⟨_,_,ht,he'.trans (he.fun_comp Complex.ofReal),hc⟩

variable [IsScalarTower ℝ ℂ Y]

lemma Prepared.mem (hf : G.Prepared ξ bg τ f c) : f ∈ G.physical ξ bg τ := by
  obtain ⟨_,_,ht,he,_⟩ := hf
  exact (Physical.input ht).congr he

lemma prepared_power {e : Exponent (D.n+1)} (he : 0 < e) : G.Prepared ξ bg τ (G.W.monomial e) 0 :=
  ⟨_,_,StrongValue.power he,Eventually.of_forall (G.point_character ξ τ e),rfl⟩

variable [CompleteSpace Y] (h : G.Probe ξ bg τ)
include h

lemma Prepared.limit (hf : G.Prepared ξ bg τ f c) : Tendsto f B.nearby (𝓝 c) := by
  obtain ⟨_,_,ht,he,hc⟩ := hf
  have hh := (ht.germ.limit.comp h.ambient).congr' he
  rw [hc] at hh
  exact Complex.continuous_re.continuousAt.tendsto.comp hh

theorem Prepared.operation [Fintype I] {F : B.X × B.Y → I → ℝ} {b : I → ℝ} {s : (I → ℝ) → ℝ}
    (hf : ∀ i, G.Prepared ξ bg τ (fun w => F w i) (b i)) (hs : AnalyticAt ℝ s b) :
    G.Prepared ξ bg τ (s ∘ F) (s b) := by
  classical
  have hl : Tendsto F B.nearby (𝓝 b) := tendsto_pi_nhds.mpr fun i => (hf i).limit h
  choose U u hu he hc using hf
  obtain ⟨V,hv,he'⟩ := Complexify.exists_local hs
  let T := fun x i => U i x
  let t := fun x i => u i x
  have hm : t (ξ B.b) = Complexify.lift b := funext hc
  refine ⟨V ∘ T,V ∘ t,StrongValue.operation hu (hm.symm ▸ hv),?_,?_⟩
  · filter_upwards [eventually_all.mpr he,hl.eventually he'] with w hw hh
    exact (congrArg V (funext hw)).trans hh
  rw [comp_apply,hm]; exact he'.self_of_nhds

theorem PreparedMap.pi [Fintype I] {F : B.X × B.Y → I → ℝ} {b : I → ℝ}
    (hf : ∀ i, G.Prepared ξ bg τ (fun w => F w i) (b i)) : G.PreparedMap ξ bg τ F b :=
  fun p => Prepared.operation h hf (p.analyticAt b)

variable {F : B.X × B.Y → E} {b : E}

theorem PreparedMap.apply [FiniteDimensional ℝ E] (hf : G.PreparedMap ξ bg τ F b)
    {s : E → ℝ} (hs : AnalyticAt ℝ s b) : G.Prepared ξ bg τ (s ∘ F) (s b) := by
  let P : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (LinearEquiv.ofFinrankEq E _ (by simp)).toContinuousLinearEquiv
  have ht := Prepared.operation h (F := P ∘ F) (b := P b)
    (fun i => hf ((ContinuousLinearMap.proj i).comp P.toContinuousLinearMap))
    (hs.comp_of_eq (P.symm.analyticAt _) (P.symm_apply_apply _))
  simpa only [comp_def,ContinuousLinearEquiv.symm_apply_apply] using ht

theorem PreparedMap.prod {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hf : G.PreparedMap ξ bg τ F b) {K : B.X × B.Y → Z} {k : Z} (hk : G.PreparedMap ξ bg τ K k) :
    G.PreparedMap ξ bg τ (fun w => (F w,K w)) (b,k) := by
  intro p
  let s := fun t : Bool → ℝ => t false + t true
  let V := fun w (i : Bool) => if i then p (0,K w) else p (F w,0)
  let u := fun (i : Bool) => if i then p (0,k) else p (b,0)
  have ht : ∀ i, G.Prepared ξ bg τ (fun w => V w i) (u i) := by
    rintro (_|_)
    · exact hf (p.comp (ContinuousLinearMap.inl ℝ E Z))
    exact hk (p.comp (ContinuousLinearMap.inr ℝ E Z))
  have hs : AnalyticAt ℝ s u := ((ContinuousLinearMap.proj false : (Bool → ℝ) →L[ℝ] ℝ).analyticAt _).add
    ((ContinuousLinearMap.proj true : (Bool → ℝ) →L[ℝ] ℝ).analyticAt _)
  have he (a : E) (b : Z) : p (a,0) + p (0,b) = p (a,b) := by rw [← map_add]; simp
  simpa only [s,u,V,comp_def,Bool.false_eq_true,ite_true,ite_false,he] using (Prepared.operation h ht hs)

end Hilbert16.Insertion.StateGraph


