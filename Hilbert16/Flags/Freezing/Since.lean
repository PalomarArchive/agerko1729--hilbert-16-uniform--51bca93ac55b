module

public import Hilbert16.Flags.Freezing.Uniform

@[expose] public section

/-! A single threshold for the whole coefficient tree. -/

noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Generated Complexify
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  (L : Layout f l n) (k : ℕ) (M : ℝ) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (i : Fin (n+1))
  (F : Point n Y → ℂ) (S : RowFormula n Y)

def FreezingTestSince (A : ℝ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ N, ∃ r > 0, ∃ C, ∀ᶠ x in T.points k (T.active i e),
      L.FrozenAt bg i F S N r (jetPrice i (T.point ord x) x.2 C) (T.point ord x)

def FreezingSince := ∃ S : RowFormula n Y,S.Stationary ∧ ∀ A ≥ M,L.FreezingTestSince k bg J i F S A

def FreezingSinceTree : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => L.FreezingSince k M bg J (top h) D.root ∧ ∀ t,FreezingSinceTree (D.next t) ((Nat.le_succ _).trans h)

variable {L k M bg J i F S} {K : Set Y} {D : Tree n Y q} {h : q ≤ n+1}

lemma FreezingSince.restrict (h : L.FreezingSince k M bg J i F) (hk : K ⊆ J) : L.FreezingSince k M bg K i F := by
  obtain ⟨S,hs,he⟩ := h
  refine ⟨S,hs,?_⟩
  intro A hA β m _ B U p T ord W hx
  exact he A hA T ⟨hx.subset.trans hk,hx.band,hx.background,hx.control⟩

lemma FreezingSinceTree.restrict (hf : L.FreezingSinceTree k M bg J D h) (hk : K ⊆ J) : L.FreezingSinceTree k M bg K D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1.restrict hk,fun t => ih (hf.2 t)⟩

lemma FreezingSinceTree.row (hf : L.FreezingSinceTree k M bg J D h) (v : List ℝ) (hv : v.length+i.val+1=q) :
    L.FreezingSince k M bg J i (D.rows v) := by
  induction v generalizing q with
  | nil =>
    cases q with
    | zero => omega
    | succ q =>
      have he : i = top h := Fin.ext (by simpa [top] using hv)
      subst i
      simpa only [Tree.rows] using hf.1
  | cons a v ih =>
    cases D with
    | pair => omega
    | step => exact ih (hf.2 a) (by simp only [List.length_cons] at hv; omega)

lemma FreezingSince.larger (h : L.FreezingSince k M bg J i F) {N : ℝ} (hm : M ≤ N) :
    L.FreezingSince k N bg J i F := by
  obtain ⟨S,hs,he⟩ := h
  exact ⟨S,hs,fun A ha => he A (hm.trans ha)⟩

lemma FreezingSinceTree.larger (hf : L.FreezingSinceTree k M bg J D h) {N : ℝ} (hm : M ≤ N) :
    L.FreezingSinceTree k N bg J D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1.larger hm,fun t => ih (hf.2 t)⟩

lemma FreezingSince.later (h : L.FreezingSince k M bg J i F) {d : ℕ} (hd : k ≤ d) :
    L.FreezingSince d M bg J i F := by
  obtain ⟨S,hs,he⟩ := h
  refine ⟨S,hs,fun A ha β m _ B U p T ord W hx => ?_⟩
  filter_upwards [he A ha T hx] with e he N
  obtain ⟨r,hr,C,hC⟩ := he N
  exact ⟨r,hr,C,hC.filter_mono (T.later hd)⟩

lemma FreezingSinceTree.later (hf : L.FreezingSinceTree k M bg J D h) {d : ℕ} (hd : k ≤ d) :
    L.FreezingSinceTree d M bg J D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1.later hd,fun t => ih (hf.2 t)⟩

lemma FreezingOn.since (hf : L.FreezingOn M bg J i F) (k : ℕ) : L.FreezingSince k M bg J i F :=
  FreezingSince.later hf (Nat.zero_le k)

lemma FreezingOnTree.since (hf : L.FreezingOnTree M bg J D h) (k : ℕ) :
    L.FreezingSinceTree k M bg J D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1.since k,fun t => ih (hf.2 t)⟩

lemma FreezingSinceTree.on (hf : L.FreezingSinceTree 0 M bg J D h) : L.FreezingOnTree M bg J D h := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨hf.1,fun t => ih (hf.2 t)⟩

end Hilbert16.Flags.Layout
