module

public import Hilbert16.Interior.Tube

@[expose] public section

/-!
# One-dimensional projections and their exceptional values (§12.34)

For a continuous image in the real line, every component of the
source contributes at most two exceptional values. A projection
need not be proper and the intervals can be unbounded.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16.Projection

/-- Membership is constant on every interval avoiding S. -/
def Splits (S : Finset ℝ) (A : Set ℝ) : Prop :=
  ∀ {I : Set ℝ}, I.OrdConnected → (∀ x ∈ I, x ∉ S) → ∀ x ∈ I, ∀ y ∈ I, x ∈ A ↔ y ∈ A

variable {A B : Set ℝ} {S T : Finset ℝ}

theorem Splits.mono (h : Splits S A) (hst : S ⊆ T) : Splits T A :=
  fun hI hT => h hI (fun x hx h' => hT x hx (hst h'))

theorem Splits.compl (h : Splits S A) : Splits S Aᶜ :=
  fun hi hs _ hx _ hy => (h hi hs _ hx _ hy).not

theorem interval (h : A.OrdConnected) : Splits {sInf A,sSup A} A := by
  intro I hi hs
  have H {x y} (hx : x ∈ I) (hy : y ∈ I) (ha : x ∈ A) : y ∈ A := by
    by_contra hb
    rcases le_total x y with hxy | hyx
    · have hm : y ∈ upperBounds A := fun z hz =>
        le_of_not_ge fun h' => hb (h.out ha hz ⟨hxy,h'⟩)
      have he := hi.out hx hy ⟨le_csSup ⟨_,hm⟩ ha,csSup_le ⟨_,ha⟩ hm⟩
      exact hs _ he (by simp)
    have hm : y ∈ lowerBounds A := fun z hz =>
      le_of_not_ge fun h' => hb (h.out hz ha ⟨h',hyx⟩)
    have he := hi.out hy hx ⟨le_csInf ⟨_,ha⟩ hm,csInf_le ⟨_,hm⟩ ha⟩
    exact hs _ he (by simp)
  exact fun _ hx _ hy => ⟨H hx hy,H hy hx⟩

def Uniform {α : Type} (s : α → Set ℝ) :=
  ∃ n : ℕ, ∀ a, ∃ S : Finset ℝ, S.card ≤ n ∧ Splits S (s a)

variable {α ι : Type} {s t : α → Set ℝ}

theorem Uniform.inter (hs : Uniform s) (ht : Uniform t) : Uniform (fun a => s a ∩ t a) := by
  obtain ⟨n,hn⟩ := hs
  obtain ⟨m,hm⟩ := ht
  refine ⟨n+m,fun a => ?_⟩
  obtain ⟨S,hs,hs'⟩ := hn a
  obtain ⟨T,ht,ht'⟩ := hm a
  refine ⟨S ∪ T,(Finset.card_union_le ..).trans (Nat.add_le_add hs ht),?_⟩
  intro I hi h x hx y hy
  exact and_congr (hs'.mono Finset.subset_union_left hi h x hx y hy)
    (ht'.mono Finset.subset_union_right hi h x hx y hy)

theorem Uniform.compl (hs : Uniform s) : Uniform (fun a => (s a)ᶜ) := by
  obtain ⟨n,hn⟩ := hs
  refine ⟨n,fun a => ?_⟩
  obtain ⟨S,hs,hs'⟩ := hn a
  exact ⟨S,hs,hs'.compl⟩

theorem Uniform.union (hs : Uniform s) (ht : Uniform t) : Uniform (fun a => s a ∪ t a) := by
  simpa only [compl_inter,compl_compl] using (hs.compl.inter ht.compl).compl

theorem iUnion [Fintype ι] {s : ι → α → Set ℝ} (hs : ∀ i, Uniform (s i)) :
    Uniform (fun a => ⋃ i, s i a) := by
  classical
  have h (k : Finset ι) : Uniform (fun a => ⋃ i ∈ k, s i a) := by
    induction k using Finset.induction_on with
    | empty => exact ⟨0,fun _ => ⟨∅,by simp,by simp [Splits]⟩⟩
    | insert i k _ ih => simpa using (hs i).union ih
  simpa using h Finset.univ

theorem image {X : Type} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {n : ℕ} (hn : ENat.card (ConnectedComponents X) ≤ n) :
    ∃ S : Finset ℝ, S.card ≤ 2*n ∧ Splits S (range f) := by
  classical
  let C := ConnectedComponents X
  have : Finite C := ENat.card_lt_top.mp (hn.trans_lt (ENat.natCast_lt_top n))
  let : Fintype C := Fintype.ofFinite _
  choose p hp using (ConnectedComponents.surjective_coe : Surjective (ConnectedComponents.mk : X → C))
  let H := fun i => f '' connectedComponent (p i)
  let S := Finset.univ.image (fun i => sInf (H i))
  let T := Finset.univ.image (fun i => sSup (H i))
  have hn' : Fintype.card C ≤ n := by
    rw [ENat.card_eq_coe_fintype_card] at hn
    exact_mod_cast hn
  have hs : S.card ≤ n := Finset.card_image_le.trans hn'
  have ht : T.card ≤ n := Finset.card_image_le.trans hn'
  refine ⟨S ∪ T,(Finset.card_union_le ..).trans (by omega),?_⟩
  have hh (i : C) : Splits (S ∪ T) (H i) := by
    have hd : (H i).OrdConnected := (isPreconnected_connectedComponent.image _ hf.continuousOn).ordConnected
    apply Splits.mono (interval hd)
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,by simp,rfl⟩)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,by simp,rfl⟩)
  intro I hi h
  have hm {x y} (hx : x ∈ I) (hy : y ∈ I) : x ∈ range f → y ∈ range f := by
    rintro ⟨z,rfl⟩
    let i := ConnectedComponents.mk z
    have hz : f z ∈ H i := ⟨z,ConnectedComponents.coe_eq_coe'.mp (hp i).symm,rfl⟩
    obtain ⟨w,_,he⟩ := (hh i hi h _ hx _ hy).mp hz
    exact ⟨w,he⟩
  exact fun _ hx _ hy => ⟨hm hx hy,hm hy hx⟩

theorem project {P X Y : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Datum P X Y} (h : D.ComponentBound)
    (p : α → P) (f : (a : α) → D.fibre (p a) → ℝ) (hf : ∀ a, Continuous (f a)) :
    Uniform (fun a => range (f a)) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨2*n,fun a => image (hf a) (hn _)⟩

end Hilbert16.Projection
