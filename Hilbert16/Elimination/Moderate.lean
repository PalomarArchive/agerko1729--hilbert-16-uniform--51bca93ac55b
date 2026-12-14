module

public import Hilbert16.Elimination.Floor
public import Hilbert16.Continuation.Sheet

@[expose] public section

/-!
# Power bounds for fixed differential expressions

The indices may include every point in a box. This permits uniform
estimates. Inverse Jacobian entries need only satisfy a power bound.
-/

noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination.Floor

variable {ι : Type*} {l : Filter ι} {D : Floor l}
  {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : ι → E}

theorem moderate_of_bounded {B : ℝ} (h : ∀ᶠ i in l, ‖f i‖ ≤ B) : D.Moderate f :=
  ⟨0,max 1 B,lt_of_lt_of_le one_pos (le_max_left _ _),h.mono fun i hi => by
    simpa using hi.trans (le_max_right 1 B)⟩

theorem moderate_const (c : E) : D.Moderate (fun _ => c) :=
  moderate_of_bounded (B := ‖c‖) (Eventually.of_forall fun _ => le_rfl)

theorem Moderate.of_le {g : ι → F} (h : D.Moderate f) (he : ∀ᶠ i in l, ‖g i‖ ≤ ‖f i‖) :
    D.Moderate g := by
  obtain ⟨n,C,hC,h⟩ := h
  refine ⟨n,C,hC,?_⟩
  filter_upwards [h,he,D.pos] with i hi he hp
  exact (mul_le_mul_of_nonneg_right he (pow_nonneg hp.le _)).trans hi

theorem Moderate.congr (h : D.Moderate f) (he : f =ᶠ[l] g) : D.Moderate g :=
  h.of_le (he.mono fun i hi => by rw [hi])

theorem Moderate.norm (h : D.Moderate f) : D.Moderate (fun i => ‖f i‖) :=
  h.of_le (Eventually.of_forall fun _ => by simp)

theorem Moderate.add (h : D.Moderate f) (k : D.Moderate g) : D.Moderate (fun i => f i + g i) := by
  obtain ⟨n,C,hC,h⟩ := h
  obtain ⟨m,B,hB,k⟩ := k
  refine ⟨max n m,C+B,add_pos hC hB,?_⟩
  filter_upwards [D.valid,h,k] with i hi hf hg
  have hl := pow_le_pow_of_le_one hi.1.le hi.2 (le_max_left n m)
  have hr := pow_le_pow_of_le_one hi.1.le hi.2 (le_max_right n m)
  calc
    _ ≤ (‖f i‖ + ‖g i‖) * D.r i ^ max n m :=
      mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hi.1.le _)
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add ((mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans hf)
        ((mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans hg)

theorem Moderate.prodMk {g : ι → F} (h : D.Moderate f) (k : D.Moderate g) :
    D.Moderate (fun i => (f i,g i)) := by
  apply (h.norm.add k.norm).of_le
  refine Eventually.of_forall fun i => ?_
  simp only [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

theorem Moderate.product {H : Type*} [NormedAddCommGroup H] {g : ι → F} {z : ι → H}
    (h : D.Moderate f) (k : D.Moderate g) (he : ∀ᶠ i in l, ‖z i‖ ≤ ‖f i‖ * ‖g i‖) :
    D.Moderate z := by
  obtain ⟨n,C,hC,h⟩ := h
  obtain ⟨m,B,hB,k⟩ := k
  refine ⟨n+m,C*B,mul_pos hC hB,?_⟩
  filter_upwards [D.pos,h,k,he] with i hi hf hg he
  rw [pow_add]
  apply (mul_le_mul_of_nonneg_right he (by positivity)).trans
  rw [mul_mul_mul_comm]
  exact mul_le_mul hf hg (by positivity) hC.le

theorem Moderate.apply [NormedSpace ℝ E] [NormedSpace ℝ F] {A : ι → E →L[ℝ] F}
    (h : D.Moderate A) (k : D.Moderate f) : D.Moderate (fun i => A i (f i)) :=
  h.product k (Eventually.of_forall fun i => (A i).le_opNorm _)

theorem Visible.inverse {f : ι → ℝ} (h : D.Visible f) : D.Moderate (fun i => (f i)⁻¹) := by
  obtain ⟨n,c,hc,h⟩ := h
  refine ⟨n,c⁻¹,inv_pos.mpr hc,?_⟩
  filter_upwards [D.pos,h] with i hi hu
  have hp := lt_of_lt_of_le (mul_pos hc (pow_pos hi _)) hu
  rw [norm_inv,inv_mul_le_iff₀ hp,← div_eq_mul_inv,le_div_iff₀ hc,mul_comm]
  exact hu

/-- A fixed power loss cannot destroy negligibility. -/
theorem Negligible.product {H : Type*} [NormedAddCommGroup H] {g : ι → F} {z : ι → H}
    (h : D.Negligible f) (k : D.Moderate g) (he : ∀ᶠ i in l, ‖z i‖ ≤ ‖f i‖ * ‖g i‖) :
    D.Negligible z := by
  obtain ⟨m,B,hB,k⟩ := k
  intro n
  have h₁ : Tendsto (fun i => D.r i * B) l (𝓝 0) := by simpa using D.zero.mul_const B
  filter_upwards [D.pos,h (n+1+m),k,he,h₁.eventually (eventually_le_nhds zero_lt_one)]
    with i hi hf hg he h₁
  calc
    _ ≤ D.r i ^ (n+1+m) * ‖g i‖ := he.trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
    _ = D.r i ^ n * (D.r i * (‖g i‖ * D.r i ^ m)) := by rw [pow_add,pow_succ]; ring
    _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hi.le _) ((mul_le_mul_of_nonneg_left hg hi.le).trans h₁)

section Expressions

variable {X Y Z A : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- Bounds on each requested jet individually. There is no common power
as the derivative order tends to infinity. -/
def JetBounds (D : Floor l) (h : X → Y) (p : ι → X) : Prop :=
  ∀ {B : Type}
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] {j : X → B}, Jet h j → D.Moderate (j ∘ p)

theorem JetBounds.polynomial {h : X → Y} {π : Z →L[ℝ] X} {p : ι → Z}
    (hJ : D.JetBounds h (π ∘ p)) (hp : D.Moderate p) {f : Z → A} (hf : JetPoly h π f) :
    D.Moderate (f ∘ p) := by
  induction hf with
  | leaf hj => exact hJ hj
  | var => exact hp
  | const c => exact moderate_const c
  | add _ _ ih ih' => exact ih.add ih'
  | linear u _ ih => exact (moderate_const u).apply ih
  | bilin u _ _ ih ih' => exact ((moderate_const u).apply ih).apply ih'

/-- Polynomial power bounds after any fixed regular implicit solve.
Only the undifferentiated inverse Jacobian is needed. -/
theorem sheet_jets {s : X → Y} {F : X × Y → Y} {U : Set X} {W : Set (X × Y)}
    (L : Sheet U W F s) (p : ι → X) (hm : ∀ᶠ i in l, p i ∈ U)
    (hp : D.Moderate p) (hs : D.Moderate (s ∘ p))
    (hi : D.Moderate (fun i => Ring.inverse (ds F (p i,s (p i)))))
    (hJ : D.JetBounds F (fun i => (p i,s (p i)))) : D.JetBounds s p := by
  let q := (ContinuousLinearMap.fst ℝ (X × Y) (Y →L[ℝ] Y))
  have hg : JetPoly F q (fun z => z.1.2) :=
    JetPoly.linear ((ContinuousLinearMap.snd ℝ X Y).comp q) JetPoly.var
  have hu : D.Moderate (Sheet.lift F s ∘ p) := (hp.prodMk hs).prodMk hi
  intro B _ _ _ j hj
  obtain ⟨G,hG,he⟩ := L.differential.jet hg (fun _ _ => rfl) hj
  have hb : D.JetBounds F (q ∘ (Sheet.lift F s ∘ p)) := hJ
  exact (hb.polynomial hu hG).congr (hm.mono fun i hi => he _ hi)

end Expressions
end Hilbert16.Elimination.Floor
