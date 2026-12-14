module

public import Hilbert16.Realization.Lists
public import Hilbert16.Gluing.Step

@[expose] public section

/-! Restrict inherited defects to the active branch. Restriction
can identify formerly distinct terms. A loss in the common rate
absorbs the multiplicity of the resulting finite list. -/

noncomputable section

namespace Hilbert16.Gluing

open Set Filter Topology

variable {O V : Set ℂ} {S : Terms ℂ} {F : ℂ → ℂ}

lemma far_on {p : ℂ → Prop} (h : ∀ᶠ z in far O, p z) (V : Set ℂ) :
    ∀ᶠ z in far V, z ∈ O → p z :=
  (eventually_inf_principal.mp h).filter_mono inf_le_left

lemma Control.restrict (h : Control (far O) S F) (hv : far V ≤ far O) : Control (far V) S F :=
  let ⟨c,hc,he⟩ := h
  ⟨c,hc,he.filter_mono hv⟩

def Term.trim (O : Set ℂ) (t : Term ℂ) : Term ℂ := ⟨O ∩ t.support,t.cost⟩

def restrictTerms (O : Set ℂ) (S : Terms ℂ) : Terms ℂ := by
  classical
  exact S.image (Term.trim O)

lemma envelope_restrict (S : Terms ℂ) (c : ℝ) {z : ℂ} (hz : z ∈ O) :
    envelope S c z ≤ S.card * envelope (restrictTerms O S) c z := by
  classical
  have hh (t : Term ℂ) (ht : t ∈ S) : t.bound c z ≤ envelope (restrictTerms O S) c z := by
    have he : t.bound c z = (t.trim O).bound c z := by
      by_cases h : z ∈ t.support <;> simp [Term.bound,Term.trim,h,hz]
    rw [he]
    exact Finset.single_le_sum (s := restrictTerms O S) (f := fun u => u.bound c z)
      (fun _ _ => Term.bound_nonneg _ _ _) (Finset.mem_image_of_mem _ ht)
  simpa only [envelope,Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hh

lemma Control.trim (h : Control (far O) S F) (hv : Grows (far V) (restrictTerms O S))
    (hz : ∀ᶠ z in far V, z ∉ O → F z = 0) : Control (far V) (restrictTerms O S) F := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [far_on he V,hv.weaken (half_lt_self hc) S.card,hz] with z he hw hz
  by_cases hm : z ∈ O
  · exact (he hm).trans ((envelope_restrict _ _ hm).trans hw)
  rw [hz hm,norm_zero]
  exact envelope_nonneg _ _ _

end Hilbert16.Gluing

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}

variable {O V : Set ℂ} {S T : Terms ℂ} {F G : ℂ → ℂ}

def Listed (i : Fin (n+1)) (O : Set ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ ε ∈ Ioc (0:ℝ) 1, ∃ S, D.Shape i ε O S ∧ Control (far O) S F

variable {D}

lemma Shape.relax (h : D.Shape i ε O S) (he : δ ≤ ε) : D.Shape i δ O S :=
  h.mono fun _ hz t ht hs => (hz t ht hs).shift le_rfl he fun h => h.false.elim

lemma Listed.restrict (h : D.Listed i O F) (hv : far V ≤ far O) : D.Listed i V F :=
  let ⟨ε,he,S,hs,hc⟩ := h
  ⟨ε,he,S,hs.filter_mono hv,hc.restrict hv⟩

lemma Listed.congr (h : D.Listed i O F) (heq : F =ᶠ[far O] G) : D.Listed i O G :=
  let ⟨ε,he,S,hs,hc⟩ := h
  ⟨ε,he,S,hs,hc.congr heq⟩

lemma Listed.zero (h : F =ᶠ[far O] 0) : D.Listed i O F :=
  ⟨1,⟨one_pos,le_rfl⟩,∅,Eventually.of_forall (by simp),Control.zero h⟩

lemma Listed.mul (h : D.Listed i O F) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ᶠ z in far O, ‖G z‖ ≤ Real.exp (C * L.reScale a b i z)) : D.Listed i O (G*F) :=
  let ⟨ε,he,S,hs,hF⟩ := h
  ⟨ε,he,S,hs,hF.mul (hs.cofactor he hc hb) (hs.grows he)⟩

lemma Listed.add (h : D.Listed i O F) (hg : D.Listed i O G) : D.Listed i O (F+G) := by
  classical
  obtain ⟨ε,he,S,hs,hf⟩ := h
  obtain ⟨δ,hd,T,ht,hg⟩ := hg
  have hm : min ε δ ∈ Ioc (0:ℝ) 1 := ⟨lt_min he.1 hd.1,(min_le_left _ _).trans he.2⟩
  have hu : D.Shape i (min ε δ) O (S ∪ T) := by
    filter_upwards [hs.relax (min_le_left ε δ),ht.relax (min_le_right ε δ)] with z h₁ h₂ t ht
    exact (Finset.mem_union.mp ht).elim (h₁ _) (h₂ _)
  exact ⟨_,hm,_,hu,(hf.mono Finset.subset_union_left).add (hg.mono Finset.subset_union_right)
    (hu.grows hm)⟩

lemma Listed.extend (h : D.Listed i O F) (hz : ∀ᶠ z in far V, z ∉ O → F z = 0) :
    D.Listed i V F := by
  classical
  obtain ⟨ε,he,S,hs,hc⟩ := h
  have ht : D.Shape i ε V (restrictTerms O S) := by
    filter_upwards [far_on hs V] with z hs t ht hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact hs hz.1 u hu hz.2
  exact ⟨ε,he,_,ht,hc.trim (ht.grows he) hz⟩

lemma Listed.shift (h : D.Listed i (D.core i δ) F) (hd : δ ∈ Ioc (0:ℝ) 1) (hj : j ≤ i) :
    D.Listed j (D.core i δ) F := by
  obtain ⟨ε,he,S,hs,hc⟩ := h
  refine ⟨min ε δ,⟨lt_min he.1 hd.1,(min_le_left _ _).trans he.2⟩,S,?_,hc⟩
  filter_upwards [hs,far_mem _] with z hs hz t ht hu
  exact (hs _ ht hu).shift hj (min_le_left _ _) fun _ =>
    (min_le_right _ _).trans ((D.core_iff hd).mp hz).2

lemma Listed.exponential (h : D.Listed i O F) :
    ∃ (S : Terms ℂ) (c k : ℝ), 0 < c ∧ 0 < k ∧ Exponential O S c k ∧ Control (far O) S F :=
  let ⟨ε,he,S,hs,hc⟩ := h
  ⟨S,1/2,1,by norm_num,one_pos,hs.exponential he,hc⟩

end Hilbert16.Flags.Layout.TestPath
