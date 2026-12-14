module

public import Hilbert16.Interior.LinkDCases
public import Hilbert16.Transfer.Rapid.Input

@[expose] public section

/-! A common exponential unit for the incoming and outgoing
layers of a damped profile. -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Relax
open Transfer.Cluster
variable {Q : Type} {n : ℕ} (B : Damped Q n)

lemma unit_with_one (h : Bridge.listed B.layers) :
    ∃ (G : Unit B.layers) (k : ℕ), G.s*k=1 := by
  let r : Option (Fin n) → ℝ := fun i => i.elim 1 B.layers.r
  have hp : ∀ i, 0 < r i := by
    rintro (_|i)
    · exact zero_lt_one
    exact B.layers.positive i
  have hr : ∀ i, Bridge.rational (r i) := by
    rintro (_|i)
    · exact ⟨1,by simp [r]⟩
    exact h i
  obtain ⟨s,hs,k,hk⟩ := common r hr hp
  let G : Unit B.layers := ⟨s,hs,k ∘ some,fun i => (hk (some i)).1,fun i => (hk (some i)).2⟩
  exact ⟨G,k none,(mul_comm _ _).trans (hk none).2.symm⟩

abbrev alphabet := (Dual.letters (profile B) 0).lift (Dual.active (profile B))

lemma layers (G : Unit B.layers) (hg : Bridge.listed B.layers) :
    Nonempty (Transfer.Cluster.Rapid.Layers (alphabet B) G.s) := by
  let M := Dual.letters (profile B) 0
  let u := Transfer.Cluster.Rapid.label G.s 0
  have h₀ : u 0 = 0 := by simp [u,Transfer.Cluster.Rapid.label,Prod.mk_zero_zero]
  have ha : ∀ i j, u (i+j)=u i+u j := by
    intro i j
    ext <;> simp [u,Transfer.Cluster.Rapid.label,mul_add]
  have hp (i) : Dual.shift 0 ((profile B).ω i) = u (G.k i) := by
    simp [Dual.shift,Dual.rate,profile,G.rate,u,Transfer.Cluster.Rapid.label,mul_comm]
  have hh (i) : (∃ a, M.left i=u a) ∧ (∃ b, M.right i=u b) := by
    cases i with
    | none => exact ⟨⟨0,h₀.symm⟩,⟨0,h₀.symm⟩⟩
    | some i =>
      cases h : (profile B).left i <;> simp only [M,Dual.letters,h,Bool.false_eq_true,↓reduceIte]
      · exact ⟨⟨0,h₀.symm⟩,⟨_,hp i⟩⟩
      exact ⟨⟨_,hp i⟩,⟨0,h₀.symm⟩⟩
  have ht (f : Option (Fin n) → Charge) (hf : ∀ i, ∃ a, f i=u a) (w : List (Option (Fin n))) :
      ∃ a, (w.map f).sum = u a := by
    induction w with
    | nil => exact ⟨0,h₀.symm⟩
    | cons i w ih =>
      obtain ⟨a,hi⟩ := hf i
      obtain ⟨b,hb⟩ := ih
      exact ⟨a+b,by rw [List.map_cons,List.sum_cons,hi,hb,ha]⟩
  have hl (w) : ∃ a, (alphabet B).left w = u a := ht M.left (fun i => (hh i).1) w.val
  have hr (w) : ∃ a, (alphabet B).right w = u a := ht M.right (fun i => (hh i).2) w.val
  choose a ha using hl
  choose b hb using hr
  refine ⟨G.pos,a,b,?_,ha,hb,?_⟩
  · change Dual.shift 0 (0,1) = (0,1)
    simp [Dual.shift,Dual.rate]
  intro w
  by_contra! he
  have hh := Dual.fast _ (origin B G hg).margin 0
  have h := hh.raise.fast w
  change 2*(2*rateFloor B G) ≤ height (↑((0:ℝ)-0)) ((alphabet B).left w) + height (↑((0:ℝ)-0)) ((alphabet B).right w) at h
  rw [ha,hb,show a w=0 by omega,show b w=0 by omega,h₀,map_zero] at h
  unfold rateFloor at h
  linarith [G.pos]

def grid (G : Unit B.layers) : Residue.Grid := ⟨G.s,1,G.pos,le_rfl⟩

lemma small {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
    {F : Transfer.Cluster.Family (alphabet B) J} (G : Unit B.layers) {k : ℕ} (hk : G.s*k=1)
    (S : Transfer.Cluster.Rapid.Scheme F G.s) : F.Small (grid B G) := by
  have ht (a : ℕ) : Transfer.Cluster.Rapid.label G.s 0 a ∈ (grid B G).S :=
    ⟨a,a,by simp [grid,Residue.Grid.charge,Transfer.Cluster.Rapid.label]⟩
  refine ⟨⟨?_,fun i => (S.first i).symm ▸ ht _,fun i => (S.second i).symm ▸ ht _⟩,S.toLayers.fast S.large⟩
  exact ⟨0,k,by simp [grid,Residue.Grid.charge,hk,S.damp]⟩

end Hilbert16.Interior.Links.Relax

