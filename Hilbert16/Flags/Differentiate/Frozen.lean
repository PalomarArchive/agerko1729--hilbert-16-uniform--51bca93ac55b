module

public import Hilbert16.Flags.Freezing.Fixed

@[expose] public section

/-! All rows of a finite-depth tree are tested past a single
buffer threshold, independently of the coefficient word. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped Classical ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {M A : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {J : Set (ι→ℂ)}
  {i : Fin (n+1)} {F : Point n (ι→ℂ) → ℂ} {D E : Tree n (ι→ℂ) q} {h : q ≤ n+1}

lemma Fixed.widen (hh : L.Fixed M) (hA : M ≤ A) : L.Fixed A :=
  ⟨hh.large.trans hA,fun _ hj => (hh.lower _ hj).trans (mul_le_mul_of_nonneg_right hA (L.coeff_pos hj).le),
    fun _ hj => (hh.upper _ hj).trans hA,fun _ hj k =>
      (hh.signed _ hj k).trans (mul_le_mul_of_nonneg_right hA (L.coeff_pos hj).le)⟩

variable (L M y bg)
structure FreezeContext : Prop where
  fixed : L.Fixed M
  analytic : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y)
  symm : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w)

def FrozenOn (i : Fin (n+1)) (F : Point n (ι→ℂ) → ℂ) :=
  ∃ S,∀ A ≥ M,L.RowFreezes bg y A i F S

def FrozenTree : {q : ℕ} → Tree n (ι→ℂ) q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => L.FrozenOn M y bg (top h) D.root ∧ ∀ t,FrozenTree (D.next t) ((Nat.le_succ _).trans h)

variable {L M y bg}
lemma FrozenOn.late (hf : L.FrozenOn M y bg i F) : ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A i F S := by
  obtain ⟨S,hS⟩ := hf
  exact ⟨S,(eventually_ge_atTop M).mono hS⟩

lemma FreezeContext.widen (hc : L.FreezeContext M y bg) (ha : M ≤ A) : L.FreezeContext A y bg :=
  ⟨hc.fixed.widen ha,hc.analytic,hc.symm⟩

lemma FrozenOn.widen (hf : L.FrozenOn M y bg i F) (ha : M ≤ A) : L.FrozenOn A y bg i F :=
  hf.imp fun _ hs B hb => hs B (ha.trans hb)

lemma FrozenTree.widen (hf : L.FrozenTree M y bg D h) (ha : M ≤ A) : L.FrozenTree A y bg D h := by
  induction q with
  | zero => trivial
  | succ _ ih => exact ⟨hf.1.widen ha,fun t => ih (hf.2 t)⟩

theorem FreezingSinceTree.frozenTree [l.NeBot] {k : ℕ} (hf : L.FreezingSinceTree k A bg J D h)
    (hJ : J ∈ 𝓝 (lift y)) (hc : L.FreezeContext M y bg) (ha : A ≤ M) : L.FrozenTree M y bg D h := by
  induction q with
  | zero => trivial
  | succ _ ih =>
    obtain ⟨S,_,hs⟩ := hf.1
    exact ⟨⟨S,fun B hb => FreezingTestSince.rowFreezes (hs B (ha.trans hb)) hJ hc.analytic hc.symm hc.fixed hb⟩,fun t => ih (hf.2 t)⟩

theorem FrozenTree.row (hd : L.FrozenTree M y bg D h) (v : List ℝ) (hv : v.length+i.val+1 = q) :
    L.FrozenOn M y bg i (D.rows v) := by
  induction q generalizing v with
  | zero => omega
  | succ q ih =>
    cases D with | step F S H =>
      cases v with
      | nil =>
        have hi : i = top h := Fin.ext (by simpa [top] using hv)
        rw [hi];exact hd.1
      | cons t v =>
        apply ih (hd.2 t) v
        rw [List.length_cons] at hv
        omega

theorem FrozenTree.frozenRows {D : Tree n (ι→ℂ) (n+1)} (hd : L.FrozenTree M y bg D le_rfl) :
    L.FrozenRows bg y D := fun i v h => (hd.row (i:=i) v (by omega)).late

end Hilbert16.Flags.Layout
