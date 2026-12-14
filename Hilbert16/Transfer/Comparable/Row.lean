module

public import Hilbert16.Transfer.Comparable.Model

@[expose] public section

/-! At a bounded mismatch keep the entire compensated kernel.
At an unbounded mismatch release its finite exponential fractions. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Comparable
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I} 
  {F : Cluster.Family M J} (P : Comparable V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

open Cluster
def term (k : List Charge) (x : Point n Y) :=
  P.coefficient k x * Complex.exp (-(Rates.key k:ℂ)*P.D.low r x) * P.Q x^Rates.order k * compensate k (P.Δ x)
def row (v : P.R.Keys) (x : Point n Y) := ∑ k ∈ P.R.fiber v, P.term k x

lemma peel {k : List Charge} (hk : Flat k) (x : Point n Y) (hx : P.Q x ≠ 0) :
    P.coefficient k x * kernel k (P.slope x,P.Q x) =
      Complex.exp (-((Rates.key k*P.ρ:ℝ):ℂ)*x.1 r) * P.term k x := by
  rw [compensated hk,slope,div_mul_cancel₀ _ hx]
  have he : Complex.exp (-(Rates.key k:ℂ)*P.Q x) =
      Complex.exp (-((Rates.key k*P.ρ:ℝ):ℂ)*x.1 r)*Complex.exp (-(Rates.key k:ℂ)*P.D.low r x) := by
    rw [← Complex.exp_add,Complex.ofReal_mul,Q,View.Clock.high]
    congr 1
    ring
  rw [he,term]
  ring

lemma rows (H : ℝ) (x : Point n Y) (hx : P.Q x ≠ 0) :
    F.truncate P.R H (P.coords x) = ∑ v ∈ (P.R.spectrum P.rate).cut (H*P.ρ),
      Complex.exp (-((v.val*P.ρ:ℝ):ℂ)*x.1 r) * P.row v x := by
  rw [Family.truncate,P.R.grouped P.rate]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [row,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨_,hf,he⟩ := (P.R.mem_fiber v).mp hk
  rw [← he]
  exact P.peel hf x hx

@[simp] lemma origin_row : P.row P.R.origin = P.coefficient [0] := by
  funext x
  simp [row,term,Rates.key,Rates.order,compensate,Cluster.pure,Cluster.value]

variable [l.NeBot]
lemma coefficient_plain {k : List Charge} (hk : P.R.Legal k) (hf : Flat k) :
    V.book.Plain J P.valid (P.coefficient k) (fun y => F.coefficient k (0,y)) :=
  (P.D.slope (fun _ hx => hx.1) P.E P.rate.ne').comp fun _ hy => P.coeff_hol hk hf hy

lemma origin_plain : V.book.Plain J P.valid (P.row P.R.origin) P.base := by
  rw [P.origin_row]
  exact P.coefficient_plain P.R.legal_zero (by simp [Flat])

lemma compensated_read (k : List Charge) : V.book.Reads J P.valid (fun x => compensate k (P.Δ x)) := by
  by_cases h₀ : P.Δ = fun x => P.E.a x.2
  · rw [h₀]
    exact Catalogue.Reads.plain (.ord (a := fun y => compensate k (P.E.a y))
      (fun y hy => (compensate_hol _ _).comp (P.E.analytic _ hy)))
  obtain ⟨s,hs,hc,he⟩ := P.E.split.resolve_left h₀
  change P.Δ = _ at he
  have ht : ∀ x ∈ P.valid, V.Good x := fun _ hx => hx.1
  have hd := P.E.dep _ hs hc
  have hu : V.book.Reads J P.valid P.Δ := he.symm ▸ P.E.read ht hd hs.le
  have hi : V.book.Reads J P.valid (fun x => (P.Δ x)⁻¹) := by
    rw [he]
    exact Catalogue.Reads.plain (P.E.reciprocal ht hd hs.le hc)
  have ha (w : List Atom) : V.book.Reads J P.valid (fun x => totalAtoms w (P.Δ x)) := by
    induction w with
    | nil => exact Catalogue.Reads.const 0
    | cons a w ih =>
      exact (((Catalogue.Reads.const a.coeff).mul (hu.pow a.degree)).mul (P.E.exponential a.exponent)).add ih
  obtain ⟨w,hw⟩ := fractions k
  refine ((ha w).mul (hi.pow (Rates.order k))).congr fun x hx => ?_
  rw [hw _ (hx.2.resolve_left h₀),div_eq_mul_inv,inv_pow]

theorem row_read (v : P.R.Keys) : V.book.Reads J P.valid (P.row v) := by
  refine Catalogue.Reads.sum fun k hk => ?_
  obtain ⟨hl,hf,he⟩ := (P.R.mem_fiber v).mp hk
  have ho := Catalogue.Reads.plain (P.coefficient_plain hl hf)
  have ht : V.book.Reads J P.valid P.Q := P.D.read (fun _ hx => hx.1) V.dep le_rfl
  exact ((ho.mul (P.D.exponential (Rates.key k))).mul (ht.pow (Rates.order k))).mul (P.compensated_read k)

end Comparable
end Hilbert16.Flags.Layout

