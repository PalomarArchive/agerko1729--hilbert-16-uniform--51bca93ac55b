module

public import Hilbert16.Flags.TaylorWords

@[expose] public section

/-!
# Expanding the segment derivative in ordinary and conjugate directions

The directions are fixed along each segment. The derivative in
the segment parameter therefore prepends exactly one letter.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {ι I : Type*} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {x : ι → X} {l : Filter ι} {U : ι → ℝ} {k N : ℕ} {a b : ℝ}

theorem derivative_sum {α : Type*} {V : Finset α} {f g : α → ℝ × X → ℂ}
    (hs : ∀ i ∈ V, Smooth l x (k+1) (f i))
    (h : ∀ i ∈ V, NearEq (zone l) (sample x) (dt (f i)) (g i)) :
    NearEq (zone l) (sample x) (dt (∑ i ∈ V, f i)) (∑ i ∈ V, g i) := by
  classical
  induction V using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Eventually.of_forall fun _ => Eventually.of_forall fun z => by simp [dt]
  | insert i V hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have ht := hs i (Finset.mem_insert_self _ _)
    have hu (j) (hj : j ∈ V) := hs j (Finset.mem_insert_of_mem hj)
    filter_upwards [ht.near,(Smooth.sum hu).near,h i (Finset.mem_insert_self _ _),
      ih hu (fun _ hj => h _ (Finset.mem_insert_of_mem hj))] with p h₁ h₂ h₃ h₄
    filter_upwards [h₁,h₂,h₃,h₄] with z hd hd' he he'
    change first (fderiv ℝ _ z) = _
    rw [fderiv_add hd hd',map_add]
    exact congrArg₂ (· + ·) he he'

theorem derivative_mul {f g : ℝ × X → ℂ} {v : X → ℂ} (hf : Smooth l x (k+1) f)
    (hv : Smooth l x (k+1) (constantAlong v)) (hd : NearEq (zone l) (sample x) (dt f) g) :
    NearEq (zone l) (sample x) (dt (f * constantAlong v)) (g * constantAlong v) := by
  filter_upwards [hf.near,(hf.product hv).near,hd] with i h₁ h₂ h₃
  filter_upwards [h₁,h₂,h₃] with p hd hd' he
  have hm := ((hasDerivAt hd).mul_const (v p.2)).unique (hasDerivAt hd')
  rw [he] at hm
  exact hm.symm

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem constantAlong_prod (D : I → X → ℂ) (w : List I) :
    constantAlong (w.map D).prod = (w.map (fun i => constantAlong (D i))).prod := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change constantAlong (D i) * constantAlong (w.map D).prod = _
    rw [ih]; rfl

variable [Fintype I] [DecidableEq I] (C : List I → ℝ × X → ℂ) (D : I → X → ℂ)

def tower (j : ℕ) : ℝ × X → ℂ :=
  ∑ w ∈ level I j, C w * constantAlong (w.map D).prod

structure Data (l : Filter ι) (U : ι → ℝ) (x : ι → X) (k N : ℕ) (b : ℝ) : Prop where
  smooth : ∀ w, w.length < N → Smooth l x (k+1) (C w)
  directions : ∀ i, Smooth l x (k+1) (constantAlong (D i))
  derivative : ∀ w, w.length < N → NearEq (zone l) (sample x)
    (dt (C w)) (∑ i, C (i :: w) * constantAlong (D i))
  last : ∀ w, w.length = N → Bounds l U x k 0 (C w)
  small : ∀ i, JetRate l U x 0 k b (D i)

namespace Data
variable {C D} (h : Data C D l U x k N b)
include h

omit [DecidableEq I] in
theorem factor (w : List I) : Smooth l x (k+1) (constantAlong (w.map D).prod) := by
  rw [constantAlong_prod]
  exact Smooth.word h.directions w

theorem tower_smooth (j : ℕ) (hj : j < N) : Smooth l x (k+1) (tower C D j) :=
  Smooth.sum fun w hw => (h.smooth w ((mem_level.mp hw).trans_lt hj)).product (h.factor w)

theorem tower_deriv (j : ℕ) (hj : j < N) :
    NearEq (zone l) (sample x) (dt (tower C D j)) (tower C D (j+1)) := by
  have he : tower C D (j+1) = ∑ w ∈ level I j,
      (∑ i, C (i :: w) * constantAlong (D i)) * constantAlong (w.map D).prod := by
    rw [tower,sum_level_succ]
    simp only [List.map_cons,List.prod_cons,Finset.sum_mul,mul_assoc]
    rfl
  rw [he]
  apply derivative_sum (k := k)
  · exact fun w hw => (h.smooth w ((mem_level.mp hw).trans_lt hj)).product (h.factor w)
  · intro w hw
    have hv := (mem_level.mp hw).trans_lt hj
    exact derivative_mul (h.smooth w hv) (h.factor w) (h.derivative w hv)

theorem tower_bound (hU : Tendsto U l atTop) : Bounds l U x k (N*b) (tower C D N) := by
  let G := JetRate.grade (zone l) (U ∘ Prod.fst) (hU.comp tendsto_fst) (sample x) 0 k
  apply G.sum
  intro w hw
  have he := mem_level.mp hw
  have ht := (JetRate.grade l U hU x 0 k).word_bound h.small w
  rw [he] at ht
  exact G.left (h.last w he) (constantAlong_bound hU ht)

end Data

def scaled (w : List I) : X → ℂ := fun z => (w.length.factorial : ℂ)⁻¹ * C w (0,z)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem tower_poly (N : ℕ) : cut 1 (poly (tower C D) N) =
    ∑ w ∈ short I N, scaled C w * (w.map D).prod := by
  rw [sum_short]
  funext z
  simp only [cut,poly,tower,Finset.sum_apply,Finset.smul_sum,Pi.mul_apply,
    constantAlong,Function.comp_apply,scaled,divided,one_pow,one_div]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro w hw
  rw [mem_level.mp hw,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,mul_assoc]

theorem Data.taylor (h : Data C D l U x k N b) (hU : Tendsto U l atTop) :
    JetRate l U x 0 k (N*b) (cut 1 (C []) - ∑ w ∈ short I N, scaled C w * (w.map D).prod) := by
  have H := taylor_endpoint (tower C D) hU N h.tower_smooth h.tower_deriv (h.tower_bound hU)
  have he : tower C D 0 = C [] := by
    funext z
    simp [tower,level,constantAlong]
  rwa [he,tower_poly] at H

end Hilbert16.Flags.TrialSegment
