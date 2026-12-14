module

public import Hilbert16.Insertion.Wide
public import Hilbert16.Flags.Intrinsic.RegisterTrim
public import Hilbert16.Flags.SeamTests

@[expose] public section

/-! Real fields read by one complex tree on an eventual collection
of registers. The filter allows arbitrary thresholds and restrictions
of the ordinary parameter neighbourhood. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer Complexify
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  (ι : Type) [Fintype ι]

structure Folio (G : StateGraph D B) (ι : Type) [Fintype ι] where
  y : ι → ℝ
  bg : Fin (D.n+1) → (ι → ℂ) → ℂ
  ρ : ComplexSpace B.Y → ι → ℂ
  analytic : AnalyticAt ℂ ρ (incline B.Y B.b)
  view : B.X × B.Y → Point D.n (ι→ℂ)
  τ : Type
  m : Filter τ
  regs : τ → D.wide.Register bg y

variable {G ι}
namespace Folio
variable (P : G.Folio ι) {q : ℕ} {U V : Tree D.n (ι→ℂ) q}
  {F H : B.X × B.Y → ℂ} {f : B.Scalar}

abbrev center := P.ρ (incline B.Y B.b)

structure Fits (U : Tree D.n (ι→ℂ) q) : Prop where
  legal : ∃ O ∈ 𝓝 (incline B.Y B.b),U.Legal (P.ρ '' O)
  checked : ∀ᶠ t in P.m,(P.regs t).panel.Checked U

def Presented (F : B.X × B.Y → ℂ) := ∃ U : Tree D.n (ι→ℂ) (D.n+1),
  P.Fits U ∧ U.root ∘ P.view =ᶠ[B.nearby] F

lemma Fits.constant (c : ℂ) : P.Fits (Panels.constant D.n (ι→ℂ) c q) := by
  let Q : D.wide.Register P.bg P.y := ⟨fun _ => ∅,fun _ => ∅⟩
  exact ⟨⟨univ,univ_mem,(Panels.Fits.constant (P:=Q.panel) c).legal⟩,
    .of_forall fun _ => (Panels.Fits.constant (J:=univ) c).checked⟩

lemma Presented.constant (c : ℂ) : P.Presented (fun _ => c) :=
  ⟨_,Fits.constant P c,by rw [Panels.constant_root];rfl⟩

variable {P}

lemma Fits.eventually (h : P.Fits U) {J : Set (ι→ℂ)} (hj : U.Legal J) :
    ∀ᶠ t in P.m,(P.regs t).panel.Fits J U :=
  h.checked.mono fun _ ht => ⟨hj,ht⟩

lemma Fits.common {I : Type} [Finite I] {T : I → Tree D.n (ι→ℂ) q} (h : ∀ i,P.Fits (T i)) :
    ∃ O ∈ 𝓝 (incline B.Y B.b),∀ i,(T i).Legal (P.ρ '' O) := by
  choose O hO hT using fun i => (h i).legal
  exact ⟨{x | ∀ i,x ∈ O i},eventually_all.mpr hO,fun i => (hT i).restrict (image_mono (fun _ hx => hx i))⟩

lemma Fits.pair (hu : P.Fits U) (hv : P.Fits V) :
    ∃ O ∈ 𝓝 (incline B.Y B.b),U.Legal (P.ρ '' O) ∧ V.Legal (P.ρ '' O) := by
  obtain ⟨O,ho,hu⟩ := hu.legal
  obtain ⟨R,hr,hv⟩ := hv.legal
  exact ⟨O∩R,inter_mem ho hr,hu.restrict (image_mono inter_subset_left),hv.restrict (image_mono inter_subset_right)⟩

lemma Fits.add (hu : P.Fits U) (hv : P.Fits V) : P.Fits (U.plus V) := by
  obtain ⟨O,ho,ha,hb⟩ := hu.pair hv
  refine ⟨⟨O,ho,Tree.legal_sum _ (by intro i _;cases i <;> assumption)⟩,?_⟩
  filter_upwards [hu.eventually ha,hv.eventually hb] with t hu hv
  exact (hu.plus hv).checked

lemma Fits.mul (hu : P.Fits U) (hv : P.Fits V) : P.Fits (U.product V) := by
  obtain ⟨O,ho,ha,hb⟩ := hu.pair hv
  refine ⟨⟨O,ho,ha.product hb⟩,?_⟩
  filter_upwards [hu.eventually ha,hv.eventually hb] with t hu hv
  exact (hu.product hv).checked

lemma Presented.congr (hf : P.Presented F) (he : F =ᶠ[B.nearby] H) : P.Presented H :=
  ⟨_,hf.choose_spec.1,hf.choose_spec.2.trans he⟩

lemma Presented.add (hf : P.Presented F) (hg : P.Presented H) : P.Presented (F+H) := by
  refine ⟨_,hf.choose_spec.1.add hg.choose_spec.1,?_⟩
  rw [Tree.plus_root];exact hf.choose_spec.2.add hg.choose_spec.2

lemma Presented.mul (hf : P.Presented F) (hg : P.Presented H) : P.Presented (F*H) := by
  refine ⟨_,hf.choose_spec.1.mul hg.choose_spec.1,?_⟩
  rw [Tree.product_root];exact hf.choose_spec.2.mul hg.choose_spec.2

def algebra (P : G.Folio ι) : B.GermRing where
  ring :=
    { carrier := {f | P.Presented (Complex.ofReal ∘ f)}
      zero_mem' := Presented.constant P 0
      one_mem' := Presented.constant P 1
      neg_mem' := fun hf => ((Presented.constant P (-1)).mul hf).congr (Eventually.of_forall fun _ => by simp)
      add_mem' := fun hf hg => (Presented.add hf hg).congr (Eventually.of_forall fun _ => (Complex.ofReal_add ..).symm)
      mul_mem' := fun hf hg => (Presented.mul hf hg).congr (Eventually.of_forall fun _ => (Complex.ofReal_mul ..).symm) }
  germ := fun hf he => Presented.congr hf (he.fun_comp Complex.ofReal)
  constants := fun c => Presented.constant P c

end Folio
end Hilbert16.Insertion.StateGraph
