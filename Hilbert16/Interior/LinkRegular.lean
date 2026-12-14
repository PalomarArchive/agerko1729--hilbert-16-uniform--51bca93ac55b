module

public import Hilbert16.Interior.LinkFront
public import Hilbert16.Interior.LinkChoice
public import Hilbert16.Interior.LinkRead
public import Hilbert16.Insertion.ReadElementary

@[expose] public section

/-! # Bounded and long regular transfers in the tested algebra -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Normal
open Bridge
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} {B : Box Q n} {p : Q} {O U : Domain Q} {K J : Set Q} {ρ δ : ℝ}
    {G : B.Kit O K ρ ρ} {A : Germ B p} {T : B.Kit U J δ δ}

theorem channels (h : Fits A G) {d : ℝ} (hs : closedBall p d ⊆ O.U) (hd : d < G.cap)
    (hp : 0 < d) (hk : IsCompact J) (hj : J ⊆ closedBall p (d/2)) (hδ : δ ≤ d/2) (b : Bool) :
    (trimmed b T hk.isClosed).Channels Bridge.sourceRings := by
  intro N z C q hi l
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  have hv (hl : low C q (slot 0)) := show Reads C (directions (trimmed b T hk.isClosed).f l ∘ q ∘ C.back) Bridge.sourceRings from by
    obtain ⟨S,hS⟩ := hl
    exact Atom.bounded_channels q hi ((hi.and hS).mono fun _ ⟨ha,hb⟩ => bounded_input T hM ha hb) l
  cases b
  · refine hv ⟨2,hi.mono fun i h => ?_⟩
    exact (sub_pos.mp ((T.mem_domain _ _).mp h.1).2.2).le
  have h₀ : ∀ᶠ i in atTop, 0 ≤ slot 0 (hits C q i) :=
    hi.mono fun _ hi => (Model.domain_sub U T.subset T.pos hi.1.1.1).2.2.1
  rcases growth_mul C q (slot 0) A.T.grid.pos h₀ with hl|H
  · exact hv hl
  exact (front (q := q) h H.some hs hd (hi.mono fun _ h => key_close T hj hδ h.1) hp).read l

theorem supply (h : AnalyticAt ℝ B.f (p,0,0)) (hr : ordinary B) :
    ∃ O K ρ, ∃ G : B.Kit O K ρ ρ, p ∈ O.U ∧ Margins O ∧ boxAtoms {a | a.Channels Bridge.sourceRings} G := by
  obtain ⟨A⟩ := germ B h hr
  obtain ⟨O,K,ρ,G,ho,_,hf⟩ := fit A h
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (O.isOpen.mem_nhds ho)
  let d := min ε G.cap / 2
  have hp : 0 < d := half_pos (lt_min hε G.pos)
  have hd := half_lt_self (lt_min hε G.pos)
  have hs : closedBall p d ⊆ O.U := (closedBall_subset_ball (hd.trans_le (min_le_left _ _))).trans he
  obtain ⟨U,J,δ,hu,hm,hs',hk,hj,hpos,hδ,hf'⟩ := small_box h.eventually_analyticAt (half_pos hp)
  obtain ⟨T⟩ := B.kit U hk hs' hpos hpos hf'
  exact ⟨U,J,δ,T,hu,hm,fun b => release b T hk.isClosed
    (.transfer (channels hf hs (hd.trans_le (min_le_right _ _)) hp hk hj hδ b))⟩

end Hilbert16.Interior.Links.Normal
