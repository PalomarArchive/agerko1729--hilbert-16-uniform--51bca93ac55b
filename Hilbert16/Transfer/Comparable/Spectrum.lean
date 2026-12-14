module

public import Hilbert16.Transfer.Clusters.Lattice
public import Hilbert16.Transfer.Tree.Index

@[expose] public section

/-! Frequencies of comparable transfers, indexed without multiplicity. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}

namespace Rates
open scoped Classical
variable {A ρ : ℝ} (R : Rates A)

def Keys := {v : ℝ // ∃ a ∈ R.S, a.1 = v}
def origin : R.Keys := ⟨0,0,R.S.zero_mem,rfl⟩

lemma key_pos (v : R.Keys) : 0 ≤ v.val := by
  obtain ⟨a,ha,ht⟩ := v.2
  exact (R.nonneg ha).trans_eq ht

def spectrum (hρ : 0 < ρ) : Transfer.Index R.Keys where
  rate v := v.val*ρ
  injective _ _ he := Subtype.ext (mul_right_cancel₀ hρ.ne' he)
  finite d := by
    have h := ((R.finite (d/ρ)).image Prod.fst).preimage (f := fun v : R.Keys => v.val) Subtype.val_injective.injOn
    refine h.subset fun v hv => ?_
    obtain ⟨a,ha,he⟩ := v.2
    exact ⟨a,⟨ha,he.le.trans ((le_div_iff₀ hρ).mpr hv)⟩,he⟩

def fiber (v : R.Keys) := (R.cut v.val).filter (fun k => key k = v.val)

@[simp] lemma mem_fiber (v : R.Keys) : k ∈ R.fiber v ↔ R.Legal k ∧ Flat k ∧ key k = v.val := by
  simp only [fiber,Finset.mem_filter,mem_cut]
  constructor
  · exact fun h => ⟨h.1.1,h.1.2.1,h.2⟩
  exact fun h => ⟨⟨h.1,h.2.1,h.2.2.le⟩,h.2.2⟩

lemma grouped (hρ : 0 < ρ) (H : ℝ) (g : List Charge → ℂ) :
    ∑ k ∈ R.cut H, g k = ∑ v ∈ (R.spectrum hρ).cut (H*ρ), ∑ k ∈ R.fiber v, g k := by
  rw [← Finset.sum_biUnion]
  · congr 1
    ext k
    simp only [mem_cut,Finset.mem_biUnion,Index.mem_cut,mem_fiber]
    constructor
    · rintro ⟨hk,hf,hv⟩
      obtain ⟨a,ha,he⟩ := hk.key
      exact ⟨⟨key k,a,hk.mem a ha,he⟩,mul_le_mul_of_nonneg_right hv hρ.le,hk,hf,rfl⟩
    rintro ⟨v,hv,hk,hf,he⟩
    exact ⟨hk,hf,he.le.trans (le_of_mul_le_mul_right hv hρ)⟩
  intro v _ w _ he
  exact Finset.disjoint_left.mpr fun k hv hw =>
    he (Subtype.ext (((R.mem_fiber _).mp hv).2.2.symm.trans ((R.mem_fiber _).mp hw).2.2))

lemma legal_zero : R.Legal [0] := by
  refine ⟨by simp,fun a k hk => ?_,by simp⟩
  have hs := hk.length_le
  have he : k=[] := by simpa using hs
  have ha := hk.subset List.mem_cons_self
  simp_all

lemma zero_only (hk : R.Legal k) (hf : Flat k) (he : key k=0) : k=[0] := by
  have ht := hk.bound hf
  rw [he] at ht
  obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil hk.nonempty
  change 2*A*(l.length:ℝ) ≤ 0 at ht
  have hv : (l.length:ℝ)=0 := by nlinarith [R.pos,Nat.cast_nonneg (α := ℝ) l.length]
  have hl : l=[] := by simpa using hv
  have hi := R.curve _ (hk.mem _ List.mem_cons_self)
  change a.1=0 at he
  rw [he,mul_zero,abs_nonpos_iff] at hi
  rw [hl,show a = 0 from Prod.ext he hi]

@[simp] lemma fiber_origin : R.fiber R.origin = {[0]} := by
  ext k
  simp only [mem_fiber,Finset.mem_singleton]
  exact ⟨fun h => R.zero_only h.1 h.2.1 h.2.2,by rintro rfl; exact ⟨R.legal_zero,by simp [Flat],rfl⟩⟩

end Rates
end Hilbert16.Transfer.Cluster

