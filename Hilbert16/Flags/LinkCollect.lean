module

public import Hilbert16.Flags.LinkRelay
public import Hilbert16.Flags.Variations.Allowance
public import Hilbert16.Flags.Variations.LaunchPool

@[expose] public section

/-! Uniform comparisons over the union of all outward traces. Decay rates may vary between traces. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}

open Deck TargetFamily
variable {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
local notation "𝒞" => (fun x => request d (φ x) (T.place x) (T.ord x))

variable {r s : ℕ} {e : Filter β}
local notation "𝒂" => proposed bg T
local notation "𝒃" => P.regained bg T i
local notation "𝓕" => Tree.root (D.centralBranch (i.val+1))
local notation "R" => T.heightPow
local notation "Γ" => (uncurry (fun x => P.arc L bg i v (𝒂 x)))

variable {F : (ι→ℂ) →L[ℂ] ℂ}
local notation "θ" => (chosen (P.step v D) bg T F)
local notation "𝒩" => (regained (P.step v D) bg T)
local notation "Λ" => (discs e (R s))
local notation "𝒰" => (fun i x => P.arc L bg i v (𝒂 x))
local notation "𝒟" => (fun (i : Fin (n+1)) => Tree.root (D.centralBranch (i.val+1)))
open TrialSegment
variable {a b : β → Point n (ι→ℂ)} {W : Set α} {C : L.Register bg y}
local notation "Q" => (P.step v D)
local notation "Z" => (T.sweep bg v (R s))
local notation "𝒲" => TrialSegment.zone e
local notation "ℋ" => (height i ∘ a)
local notation "Δ" => (fun x => stride F (a x) (b x))
local notation "τ" => (fun x : β × ℝ => θ (prev i) (Prod.fst x) + Complex.ofReal (Prod.snd x)*Δ (Prod.fst x))
local notation "𝓑" => lift y
variable {tag : β → α × ℂ}
local notation "𝒑" => (fun x : β × ℝ => P.upperAlong L bg i v F (a (Prod.fst x)) (b (Prod.fst x)) (Prod.snd x))
local notation "𝒒" => (fun x : β × ℝ => P.lowerAlong L bg i v F (a (Prod.fst x)) (b (Prod.fst x)) (Prod.snd x))
local notation "ℰ" => (fun x => P.swing L bg i v (b x) (Δ x))
local notation "𝓕₀" => (fun x => (x,θ i x))
local notation "𝓕₁" => (fun x : β × ℝ => (Prod.fst x,τ x))
local notation "ℓ" => (P.lowerAt bg Z i)
local notation "𝓤" => (P.regained bg Z i)
local notation "𝓢" => (Sourced Q bg y A p k W i a b tag e T φ)
variable [l.NeBot] {Z' : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)}
    {G : Set (L.RaySet bg y)}
local notation "𝓡" => (Outward.triple Z' E' G)
local notation "𝓣" => (Outward.together Z' E' G)
local notation "𝓜" => (TracePoint n Y (α × ℂ))
attribute [local irreducible] sampleBorder

variable {A' : ∀ i : Fin (n+1),Set (Outward.Traced i (ι→ℂ) (α × ℂ))}
    {j : Junction n (ι→ℂ)}

theorem PassageLink.projected
    (h : ∀ s ∈ A' i,P.PassageLink Z' E' G i v D F s.j.before s.j.after s.tag s.j.l)
    (hc : L.FreezeContext M y bg) (hp : (Outward.collect (L:=L) (bg:=bg) (y:=y) A').Projects i j) :
    ∃ tr,P.PassageLink Z' E' G i v D F j.before j.after tr j.l := by
  have ha := hp.arrives
  obtain ⟨_,tr,ht⟩ := hp
  have hu := ht.mono_right inf_le_left
  have hs (V : 𝓜 → Prop) (hv : ∀ s ∈ A' i,∀ᶠ x in s.j.l,V (s.j.record s.tag x)) :
      ∀ᶠ x in j.l,V (j.record tr x) :=
    hu.eventually ((Outward.gathered A').mpr hv)

  let H := fun (u : 𝓜) => P.swing L bg i v u.after (stride F u.before u.after)
  have he : Tendsto (fun x => TracePoint.mk (j.before x) (H (j.record tr x)) (tr x)) j.l ((𝓣).pool i) :=
    fun V hV => hs (fun u => TracePoint.mk u.before (H u) u.tag ∈ V) fun s ht => (h s ht).endpoint.pool hV
  refine ⟨tr,?_,?_,?_,?_,⟨he,fun _ hb => pool_pairs_of_border he ha hb⟩,?_⟩
  · exact fun V hV => hs (fun u => u.before.2 ∈ V) fun s ht => (h s ht).upper hV
  · exact fun V hV => hs (fun u => u.after.2 ∈ V) fun s ht => (h s ht).lower hV
  · exact hs (fun u => (D.centralBranch (i.val+1)).root u.before=0 ∧ (D.centralBranch i.val).root u.after=0)
      fun s ht => (h s ht).roots
  · exact fun hi => hs (fun u => L.Balanced bg u.after ∧ P.solves 0 u.after) fun s ht => (h s ht).tip hi
  intro hi u w
  let U := fun (x : 𝓜) t => P.upperAlong L bg i v F x.before x.after t
  let V := fun (x : 𝓜) t => P.lowerAlong L bg i v F x.before x.after t
  have hz (V : 𝓜 → ℝ → Prop)
      (hv : ∀ s ∈ A' i,∀ᶠ x in TrialSegment.zone s.j.l,V (s.j.record s.tag x.1) x.2) :
      ∀ᶠ x in TrialSegment.zone j.l,V (j.record tr x.1) x.2 := by
    refine eventually_prod_principal_iff.mpr (hs (fun u => ∀ t ∈ Icc (0:ℝ) 1,V u t) ?_)
    exact fun s ht => eventually_prod_principal_iff.mp (hv s ht)
  have hh := fun s ht => (h s ht).segment hi
  have he : Tendsto (fun x => TracePoint.mk (u x) (w x) (tr x.1)) (TrialSegment.zone j.l) ((𝓣).pool i) :=
    fun S hS => hz (fun x t => TracePoint.mk (U x t) (V x t) x.tag ∈ S) fun s ht => (hh s ht).1.pool hS
  have hf : L.Paired bg i (j.before ∘ Prod.fst) u (TrialSegment.zone j.l) := by
    refine ⟨?_,?_,?_⟩
    · exact hz (fun x t => L.Balanced bg (U x t) ∧ ∀ j,¬L.dep j → x.before.1 j=(U x t).1 j)
        fun s ht => (hh s ht).2.1.equalFree
    · exact fun k => hz (fun x t => ‖(U x t).2-x.before.2‖ ≤ |(recoveredPlace x.before).im|^k)
        fun s ht => (hh s ht).2.1.powers k
    exact fun k hk S hS => hz (fun x t => coord k (U x t)-coord k x.before ∈ S)
      fun s ht => (hh s ht).2.1.close k hk hS
  have hall (A : X → X → Prop) (hA : ∀ {γ : Type} {μ : Filter γ} {c d : γ → X},
      L.ExponentialGap bg i c d μ → SideGrowth y i c μ → ∀ᶠ x in μ,A (c x) (d x)) :
      ∀ᶠ x in TrialSegment.zone j.l,A (j.before x.1) (u x) :=
    hz (fun x t => A x.before (U x t)) fun s ht => (hh s ht).2.2.1 A hA
  have hf' : Tendsto u (TrialSegment.zone j.l) (L.sampleBorder y bg i true) :=
    hc.allowance (ha.comp tendsto_fst) hf.equalFree (hall (Allowance i) fun h hg => h.allowance hg)
  refine ⟨⟨he,fun _ hb => pool_pairs_of_border he hf' hb⟩,hf,hall,?_,?_⟩
  · exact hs (fun x => P.arc L bg (prev i) v x.after 0=x.after) fun s ht => (hh s ht).2.2.2.1
  exact hz (fun x t => ∃ r,P.Capture L bg ((prev i).val+1) (shift v (lowerPoint (prev i) x.after)
    (Complex.ofReal t*stride F x.before x.after)) r) fun s ht => (hh s ht).2.2.2.2

end Profile
end Hilbert16.Flags.Layout
