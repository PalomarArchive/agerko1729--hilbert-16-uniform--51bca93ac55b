module

public import Hilbert16.Interior.ExprPower
public import Hilbert16.Interior.ExprDerivative

@[expose] public section

/-!
# Promoting encoded scalar conditions from points to intervals

Compact analytic presentations have uniformly bounded
exceptional values on the real line. A generic ultrafilter
therefore cannot witness a merely isolated equality of
two prescribed scalar expressions.
-/

noncomputable section
open Set Filter
namespace Hilbert16.Interior.Scene
open Projection

variable {α F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {U : Generic α}

theorem Ribbon.encoded (I : Ribbon U) : Encoded I.area := by
  have hh := ((Known.ident (Encoded.univ (α := α) (E := ℝ))).interval I.area I.open' I.connected).yes
  convert hh using 1
  ext a x
  simp [whereAt]

theorem Generic.strip (U : Generic α) : ∀ᶠ (z : Line α) in U.line, z.2 ∈ Ioo (-1) 1 := by
  change ∀ᶠ (z : Point α) in U.filter, z.2.1 ∈ Ioo (-1) 1
  filter_upwards [U.inside] with z hz
  have h := mem_ball_zero_iff.mp hz
  exact abs_lt.mp ((le_max_left _ _).trans_lt h)

theorem Generic.promote (U : Generic α) {s : α → Set ℝ} (hs : Encoded s)
    (he : ∀ᶠ (z : Line α) in U.line, z.2 ∈ s z.1) : ∀ᶠ z in U.base, z.2 ∈ s z.1 := by
  let I : Ribbon U := ⟨fun _ => Ioo (-1) 1,fun _ => isOpen_Ioo,fun _ => ordConnected_Ioo,U.strip⟩
  have h := (hs.inter I.encoded).bounded (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    (fun _ _ h => Ioo_subset_Icc_self h.2)
  obtain ⟨n,hn⟩ := h.uniform
  choose T ht ht' using hn
  obtain ⟨J,hJ⟩ := Ribbon.gap U T ht
  have hg : ∀ᶠ (z : Line α) in U.line, J.area z.1 ⊆ s z.1 := by
    filter_upwards [J.physical,I.physical,he] with z hj hi hs
    exact fun y hy => ((ht' _ (J.connected _) (hJ _) _ hj _ hy).mp ⟨hs,hi⟩).1
  exact U.base_of (J.restrict (fun p => J.area p ⊆ s p) hg)
    (fun _ _ h => (Ribbon.of_restrict h).2 (Ribbon.of_restrict h).1)

def Trace (U : Generic α) (f : Line α → F) :=
  ∃ I : Ribbon U, Known I.area (fun p x => f (p,x))

namespace Trace

variable {f g : Line α → F}

theorem congr (h : Trace U f) (he : f =ᶠ[U.base] g) : Trace U g := by
  obtain ⟨I,hI⟩ := h
  obtain ⟨J,hJ⟩ := U.ribbon he
  exact ⟨I.inter J,(hI.restrict (I.inter J).encoded (fun _ _ h => h.1)).congr (fun p x h => hJ p x h.2)⟩

theorem pair {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {v : Line α → G} (h : Trace U f) (k : Trace U v) : Trace U (fun z => (f z,v z)) := by
  obtain ⟨I,hI⟩ := h
  obtain ⟨J,hJ⟩ := k
  exact ⟨I.inter J,(hI.restrict (I.inter J).encoded (fun _ _ h => h.1)).pair
    (hJ.restrict (I.inter J).encoded (fun _ _ h => h.2))⟩

theorem lift_eq (h : Trace U f) (k : Trace U g) (he : f =ᶠ[U.line] g) : f =ᶠ[U.base] g := by
  obtain ⟨I,hI⟩ := h.pair k
  have ht := (hI.fst.sub hI.snd).equation
  have hv := U.promote ht ((I.physical.and he).mono fun _ h => ⟨h.1,sub_eq_zero.mpr h.2⟩)
  exact hv.mono fun _ h => sub_eq_zero.mp h.2

theorem lift_pos {f : Line α → ℝ} (h : Trace U f) (he : ∀ᶠ z in U.line, 0 < f z) :
    ∀ᶠ z in U.base, 0 < f z := by
  obtain ⟨I,hI⟩ := h
  exact (U.promote hI.positive (I.physical.and he)).mono fun _ h => h.2

end Trace

theorem Controlled.trace {f : ScalarAt α} (h : Controlled U f) : Trace U f := by
  obtain ⟨A,hA⟩ := Controlled.prepare (fun _ : Unit => h) zero_lt_one le_rfl
  obtain ⟨I,hI⟩ := U.ribbon hA
  refine ⟨I,?_⟩
  exact ((Known.ident I.encoded).run id A (fun _ _ h => (hI _ _ h).1) ()).congr fun _ _ h => (hI _ _ h).2 ()

theorem Expr.real_trace {f : Line α → ℝ} (h : Expr U (fun z => (f z:ℂ))) : Trace U f := by
  obtain ⟨I,hI⟩ := h.control.trace
  exact ⟨I,hI.re⟩

end Hilbert16.Interior.Scene

