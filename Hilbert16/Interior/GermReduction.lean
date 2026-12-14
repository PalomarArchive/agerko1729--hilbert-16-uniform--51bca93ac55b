module

public import Hilbert16.Flags.Germ
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

/-! # Finite generation by polynomial remainders -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Flags.AnalyticGerm

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E} {b : F}

abbrev RealGerm (a : E) := AnalyticGerm ℝ ℝ a

def pull (u : E → F) (hu : AnalyticAt ℝ u a) (he : u a = b) : RealGerm b →+* RealGerm a where
  toFun g := ⟨g.val.compTendsto u (he ▸ hu.continuousAt.tendsto),by
    refine ⟨g.rep ∘ u,g.analytic.comp_of_eq hu he,?_⟩
    conv_rhs => rw [← of_rep g]
    rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' x y := by
    apply Subtype.ext
    rw [← of_rep x,← of_rep y]
    rfl
  map_add' x y := by
    apply Subtype.ext
    rw [← of_rep x,← of_rep y]
    rfl

theorem pull_of {u : E → F} (hu : AnalyticAt ℝ u a) (he : u a = b)
    {f : F → ℝ} (hf : AnalyticAt ℝ f b) : pull u hu he (of f hf) = of (f ∘ u) (hf.comp_of_eq hu he) := rfl

theorem of_sum {ι : Type} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i, AnalyticAt ℝ (f i) a) :
    of (fun z => ∑ i ∈ s, f i z) (s.analyticAt_fun_sum fun i _ => hf i) = ∑ i ∈ s, of (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert i t h ih =>
    simp only [Finset.sum_insert h]
    rw [← ih]
    rfl

theorem of_pow {f : E → ℝ} (hf : AnalyticAt ℝ f a) (m : ℕ) :
    of (fun x => f x ^ m) (hf.fun_pow m) = of f hf ^ m := by
  induction m with
  | zero => simp; rfl
  | succ n ih =>
    simp only [pow_succ]
    rw [← ih]
    rfl

variable {R S : Type} [CommRing R] [CommRing S] {m : ℕ}

def remainder (p : R →+* S) (v : S) (c : Fin m → R) := ∑ i, p (c i) * v^i.val

def coefficients (p : R →+* S) (v : S) (m : ℕ) (I : Ideal S) : Submodule R (Fin m → R) where
  carrier := {c | remainder p v c ∈ I}
  zero_mem' := by simp [remainder]
  add_mem' {a b} ha hb := by
    change remainder p v (a+b) ∈ I
    simpa [remainder,add_mul,Finset.sum_add_distrib] using I.add_mem ha hb
  smul_mem' r a ha := by
    change remainder p v (r • a) ∈ I
    simpa [remainder,smul_eq_mul,Finset.mul_sum,mul_assoc] using I.mul_mem_left (p r) ha

theorem fg_of_remainders [IsNoetherianRing R] (p : R →+* S) (v : S) {I : Ideal S} {g : S}
    (hg : g ∈ I) (h : ∀ f ∈ I, ∃ (u : S) (c : Fin m → R), f = g*u + remainder p v c) : I.FG := by
  classical
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian (coefficients p v m I)
  let t := insert g (s.image (remainder p v))
  let J := Ideal.span (t : Set S)
  have hj : g ∈ J := Ideal.subset_span (Finset.mem_insert_self ..)
  have ht : J ≤ I := by
    apply Ideal.span_le.mpr
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hf
    · exact hg
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hf
    exact (show c ∈ coefficients p v m I from hs ▸ Submodule.subset_span hc)
  have hm : coefficients p v m I ≤ coefficients p v m J := by
    rw [← hs,Submodule.span_le]
    exact fun c hc => Ideal.subset_span (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc))
  refine ⟨t,le_antisymm ht fun f hf => ?_⟩
  obtain ⟨u,c,rfl⟩ := h f hf
  have hc : c ∈ coefficients p v m I := by
    change remainder p v c ∈ I
    simpa using I.sub_mem hf (I.mul_mem_right u hg)
  exact J.add_mem (J.mul_mem_right u hj) (hm hc)

end Hilbert16.Flags.AnalyticGerm
