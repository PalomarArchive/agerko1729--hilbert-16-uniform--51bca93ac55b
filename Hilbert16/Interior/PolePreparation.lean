module

public import Hilbert16.Interior.PoleSignals

@[expose] public section

/-!
# Finite initial preparation for all planar polynomial systems (§12.19)

One branch contains the translated numerator and denominator
for every candidate pole center and both signs. All weights
are already fixed when the far and near cutoffs are chosen.
Only a bounded number of vertical lines are excluded.
-/

noncomputable section
open Set Filter
namespace Hilbert16.Interior.Poles
open Scalar Base

variable {m : ℕ} {ε : ℝ}

abbrev Code (m : ℕ) (ε : ℝ) := Label (Connector.Data m) (Signal m) ε

def velocity (b : ℝ → Coeff m) (x : ℝ) (i : Fin (m+1)) := deriv (fun t => b t i) x

def values (p : Connector.Data m) (b : ℝ → Coeff m) (x : ℝ) :=
  records (specialize p.1 x) (specialize p.2 x) (b x) (velocity b x)

structure Slice (p : Connector.Data m) (I : Set ℝ) (A : Code m ε) where
  degree : Fin (m+1)
  roots : ℝ → Coeff m
  moving : Motion (specialize p.1) roots degree I
  region : I ⊆ A.region p
  agrees : EqOn (A.run p) (values p roots) I

structure Preparation (m : ℕ) (ε : ℝ) where
  size : ℕ
  code : Fin size → Code m ε
  bound : ℕ
  cuts : Connector.Data m → Finset ℝ
  card : ∀ p, (cuts p).card ≤ bound
  supply : ∀ p, ¬ Vertical p.1 → ∀ I : Set ℝ, IsOpen I → I.OrdConnected → I.Nonempty →
    (∀ x ∈ I, x ∉ cuts p) → ∃ i, Nonempty (Slice p I (code i))

theorem preparation (m : ℕ) (he : 0 < ε) (hu : ε ≤ 1) : Nonempty (Preparation m ε) := by
  classical
  have h : AlgebraicData (data (m := m)) := algebraic_data m
  obtain ⟨L,hL⟩ := (h.cover he).library
  have hd : AlgebraicData (fun (p : Connector.Data m) x u => u = specialize p.1 x) := denominator _
  obtain ⟨n,hn⟩ := branches (R := fun (p : Connector.Data m) x u => u = specialize p.1 x) (fun {_} F z => hd F z)
  choose S hS hM using hn
  let B := fun p => S p ∪ L.cuts p
  refine ⟨⟨L.size,L.label,n+L.bound,B,fun p =>
    (Finset.card_union_le ..).trans (Nat.add_le_add (hS p) (L.card p)),?_⟩⟩
  intro p hp I ho hi hn hs
  have h₁ (x) (hx : x ∈ I) : x ∉ S p := fun h => hs x hx (Finset.mem_union_left _ h)
  have h₂ (x) (hx : x ∈ I) : x ∉ L.cuts p := fun h => hs x hx (Finset.mem_union_right _ h)
  rcases hM p I _ ho hi h₁ (fun x _ => analytic_specialize p.1 x) (fun _ _ => rfl) with hv|⟨b,k,hb⟩
  · exact (hp (vertical ho hn hv)).elim
  have ha : AnalyticOnNhd ℝ (values p b) I := fun x hx =>
    records_at (analytic_specialize p.1 x) (analytic_specialize p.2 x) (hb.analytic x hx)
      (AnalyticAt.pi fun i => (analytic_project (hb.analytic x hx) i).deriv)
  have ht (x) (hx : x ∈ I) : data p x (values p b x) :=
    ⟨b x,velocity b x,⟨k,hb.factor x hx⟩,fun i => hb.slope ho hx (derivative_specialize p.1 x) i,rfl⟩
  obtain ⟨i,hi,hh⟩ := Library.tracks hu hL ho hi hn h₂ ha ht
  exact ⟨i,⟨⟨k,b,hb,hi,hh⟩⟩⟩

theorem polynomial_fields (m : ℕ) (he : 0 < ε) (hu : ε ≤ 1) :
    ∃ L : Preparation m ε, ∀ P Q : Dulac.Poly, P.totalDegree ≤ m → Q.totalDegree ≤ m → P ≠ 0 →
    ∃ p : Connector.Data m, (∀ z, Connector.system p z = Dulac.field P Q z) ∧
      ∀ I : Set ℝ, IsOpen I → I.OrdConnected → I.Nonempty → (∀ x ∈ I, x ∉ L.cuts p) →
        ∃ i, Nonempty (Slice p I (L.code i)) := by
  obtain ⟨L⟩ := preparation m he hu
  refine ⟨L,fun P Q hp hq hh => ?_⟩
  obtain ⟨a,ha⟩ := Connector.represent hp
  obtain ⟨b,hb⟩ := Connector.represent hq
  exact ⟨(a,b),fun z => Prod.ext (ha z) (hb z),L.supply _ (nonvertical hh ha)⟩

variable {p : Connector.Data m} {I : Set ℝ} {A : Code m ε} (B : Slice p I A)

theorem Slice.formula {x : ℝ} (hx : x ∈ I) (i : Signal m) :
    values p B.roots x i =
      (A.chart.lead i).eval p (A.center p) |x-A.center p| *
        A.chart.shape (A.chart.args p (A.center p) |x-A.center p|) i := by
  rw [← B.agrees hx]
  simp only [Label.run,Chart.branch,Chart.formula,side_abs (B.region hx).1]

theorem Slice.zero {x : ℝ} (hx : x ∈ I) (he : ε ≤ 1) (i : Signal m) :
    values p B.roots x i = 0 ↔ (A.chart.lead i).coefficient p (A.center p) = 0 := by
  rw [← B.agrees hx]
  exact A.chart.branch_zero _ _ he _ (B.region hx) _

end Hilbert16.Interior.Poles
