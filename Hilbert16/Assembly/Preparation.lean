module

public import Hilbert16.Assembly.Connector
public import Hilbert16.Assembly.Alternating

@[expose] public section

/-!
# Prepared interior rules (§§12–13)

This is the input that remains to be constructed by scalar
subdivision and the terminal rules. It concerns single interior
passages, before assembling words or claiming a cycle bound.
No hypothesis of a uniform number of cycles or a uniform
number of points in fibres is included.
-/

namespace Hilbert16.Assembly

open Dulac Set Function Filter
open scoped Topology

noncomputable section

variable (d : ℕ) (P Z α β : Type)
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure Prepared where
  n : ℕ
  m : ℕ
  param : Poly → Poly → P
  project : Connector.Label → P →L[ℝ] Connector.Data d
  fieldData : ∀ A B : Poly, A.totalDegree ≤ d → B.totalDegree ≤ d →
    ∃ p, Connector.system p = field A B ∧ ∀ l, project l (param A B) = Connector.orient l p
  cells : ∀ A B : Poly, A.totalDegree ≤ d → B.totalDegree ≤ d → A ≠ 0 →
    Geometry.Subdivision (Metric.ball 0 1) α n m (field A B)
  interior : β → Rule P (Aux d Z)
  serves : ∀ (A B : Poly) (hA : A.totalDegree ≤ d) (hB : B.totalDegree ≤ d) (hn : A ≠ 0)
    (i : α) (C : Set Plane), C ∈ inSquare A B → ∀ x ∈ C, ∀ y ∈ C,
      Surface.Runs (field A B) ((cells A B hA hB hn).cell i) x y →
        ∃ b z, Nonempty (Physical (interior b) (param A B) (field A B) (x,y) z)

variable {d P Z α β}

namespace Prepared

variable (D : Prepared d P Z α β) (A : Connector.Transfer d)

abbrev Words := Σ k : Fin D.n, I k.val → Connector.Label × β

def rules (w : D.Words) : I (2*w.1.val+1) → Rule P (Aux d Z) :=
  zip (fun i => connector A (D.project (w.2 i).1) (w.2 i).1)
    (fun i => D.interior (w.2 i).2)

private theorem runs_between {V : Plane → Plane} {γ : ℝ → Plane} {u v : ℝ} {U : Set Plane}
    (hd : ∀ t, HasDerivAt γ (V (γ t)) t) (h : u < v) (hu : ∀ t ∈ Icc u v, γ t ∈ U) :
    Surface.Runs V U (γ u) (γ v) := by
  refine ⟨v-u,(fun t => γ (t+u)),sub_pos.mpr h,by simp,by simp,fun t ht => ?_⟩
  exact ⟨solution_shift hd u t,hu _ (by constructor <;> linarith [ht.1,ht.2])⟩

private theorem next_time {t : ℕ → ℝ} {T : ℝ} {γ : ℝ → Plane} {k : ℕ}
    (he : t (k+1) = t 0+T) (hp : Periodic γ T) (ε : ℝ) (i : I k) :
    γ (t (i.val+1)-ε) = γ (t (finRotate (k+1) i).val-ε) := by
  rcases i with ⟨j,hj⟩
  by_cases h : j < k
  · rw [finRotate_of_lt h]
  have : j = k := by omega
  subst j
  rw [finRotate_last']
  change γ (t (k+1)-ε) = γ (t 0-ε)
  rw [he,show t 0+T-ε = t 0-ε+T by ring,hp]

theorem from_word {B E : Poly} (hB : B.totalDegree ≤ d) (hE : E.totalDegree ≤ d) (hn : B ≠ 0)
    {w : Geometry.PassageWord α D.n} {C : Set Plane} (hC : C ∈ inSquare B E)
    (hw : (D.cells B E hB hE hn).Realizes w C) :
    ∃ w' : D.Words, ∃ x, target (D.rules A w') (D.param B E) (field B E) C x := by
  classical
  obtain ⟨p,he,hp⟩ := D.fieldData _ _ hB hE
  obtain ⟨γ,T,t,δ,hγ,him,_,hper,_,hδ,ht,H⟩ := hw
  let k := w.1.val
  let q := D.param B E
  let V := field B E
  let S := D.cells B E hB hE hn
  have hmem (r) : γ r ∈ C := him.subset (mem_range_self r)
  have hγ' : ∀ s, HasDerivAt γ (Connector.system p (γ s)) s := by rwa [he]
  have hi (i : I k) : Geometry.axis (w.2 i).1 (Connector.system p (γ (t i.val))) ≠ 0 := by
    rw [he]
    apply ((H δ hδ le_rfl i).2.1 _ (show t i.val ∈ Icc (t i.val-δ) (t i.val+δ) by
      constructor <;> linarith)).2
  choose b r hr hsmall using fun i => Connector.short A hγ' (hi i)
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 δ ∧ ∀ i, ε < r i :=
    (show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 δ from Ioo_mem_nhdsGT hδ).and
      (eventually_all.mpr fun i => (gt_mem_nhds (hr i)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε,hε,heps⟩ := hh.exists
  let u := fun i : I k => γ (t i.val-ε)
  let v := fun i : I k => γ (t i.val+ε)
  let l := fun i : I k => ((w.2 i).1,b i)
  have hu (i) : u i ∈ C := hmem _
  have hv (i) : v i ∈ C := hmem _
  have hf (i) : ∃ z : Aux d Z, Nonempty
      (Physical (connector A (D.project (l i)) (l i)) q V (u i,v i) z) := by
    have h₀ : t i.val-ε < t i.val+ε := by linarith [hε.1]
    obtain ⟨hmatch,hspeed⟩ := hsmall i (t i.val-ε) (t i.val+ε)
      (by linarith [heps i]) h₀ (by linarith [heps i])
    have hq : D.project (l i) q = Connector.orient (l i) p := hp _
    apply physical_connector
    · intro s
      rw [hq,Connector.orient_field,he]
    · rw [hq]
      exact hmatch.1
    rw [hq]
    exact runs_between hγ h₀ hspeed
  have hg (i : I k) : ∃ b z, Nonempty (Physical (D.interior b) q V
      (v i,u (finRotate (k+1) i)) z) := by
    apply D.serves B E hB hE hn (w.2 i).2 C hC _ (hv _) _ (hu _)
    have ha := H ε hε.1 hε.2.le i
    have hs : Surface.Runs V (S.cell (w.2 i).2) (v i) (γ (t (i.val+1)-ε)) :=
      runs_between hγ ha.1 (fun s hs => ha.2.2 ⟨s,hs,rfl⟩)
    rw [next_time ht hper ε i] at hs
    exact hs
  choose c z hz using hg
  refine ⟨⟨w.1,fun i => (l i,c i)⟩,?_⟩
  exact zip_target _ _ u v hu hv hf (fun i => ⟨z i,hz i⟩)

end Prepared
end
end Hilbert16.Assembly
