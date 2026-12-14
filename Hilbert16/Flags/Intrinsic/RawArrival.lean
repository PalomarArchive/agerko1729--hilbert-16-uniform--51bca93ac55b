module

public import Hilbert16.Flags.Intrinsic.RawTriple

@[expose] public section

/-! Description of the actual ordinary projection and the restored
branches for the two forms of forward sampling. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {r : Option ℝ} (T : L.Moving m A B U p r)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (y : ι → ℝ) (P : Profile n ι) (a : α)
  (b : (ι→ℂ) → (ι→ℂ)) (Z : ℕ → β × ℂ → Point n (ι→ℂ)) (k : ℕ)
local notation "Y" => (ι→ℂ)
local notation "m₀" => T.points 0 (T.zone 0)
attribute [local irreducible] Moving.points sampleBorder

structure Arrival where
  target : L.TargetFamily m₀ B («Y»:=ι→ℂ)
  pilot : β × ℂ → Y
  arc : β × ℂ → ℂ → Y
  forward : Tendsto (Complex.re ∘ target.place) m₀ atTop
  anchor : target.anchor = fun _ => a
  place : target.place=Prod.snd
  near : Tendsto pilot m₀ (𝓝 (lift y))
  offset : ∀ᶠ x in m₀,target.ord x - pilot x ∈ P.offsets
  landing : P.Landing bg y target arc k
  bottom : Z 0 = fun x => L.jointPoint bg a (x.2,b (pilot x))
  read : ∀ i : Fin (n+1),T.AgreesAt i (Z (i.val+1)) (P.regained bg target i)
  active : ∀ i δ,δ ∈ Ioc (0:ℝ) 1 → ∀ η,δ < η → T.points 0 (T.active i δ) ≤ target.part A (U+1) i η

variable {T bg y P a b Z k} {g : α→ℂ×(ι→ℂ)→ι→ℂ} {φ : β→ℂ→ι→ℂ}
local notation "H" => Arrival T bg y P a b Z k
lemma Arrival.make (h : T.ForwardLanding bg y P a k (state g (fun _ => a) φ) φ)
    (he : Tendsto (uncurry φ) m₀ (𝓝 (lift y))) (hw : Z 0 = base L bg (fun _ => a) φ b)
    (hr : ∀ i : Fin (n+1),T.AgreesAt i (Z (i.val+1)) (fun x => inputRow L bg P g k a (φ x.1) i x.2)) :
    Nonempty H := by
  obtain ⟨hu,X,ha,hp,ho,_,hl,hv,hx⟩ := h
  refine ⟨X,uncurry φ,_,by rwa [hp],ha,hp,he,?_,hl,hw,?_,hx⟩
  · rw [ho];exact hv.mono fun _ h => h.self_of_nhds
  intro i
  have hi : P.regained bg X i = fun x => inputRow L bg P g k a (φ x.1) i x.2 := by
    funext x
    rw [Profile.regained,Profile.proposed,ha,hp,ho]
    rfl
  rw [hi];exact hr i

lemma GeneratesRay.arrives {F : TestPath.FixedSet L bg y} (h : GeneratesRay L bg y P g b k F) :
    Nonempty (Arrival F.T.moving bg y P F.a b F.inputs k) := by
  obtain ⟨_,_,φ,hφ,_,hb,hf,ht⟩ := h
  exact Arrival.make (φ:=fun _ => φ) (g:=g) hf (hφ.comp (onward.arrives F.T 0))
    (congrArg (fun f => f ∘ Prod.snd) hb) ht.read

lemma GeneratesBatch.arrives [l.NeBot] {F : L.RaySet bg y} {d : ℕ} (h : GeneratesBatch L bg y P g b d k F) (v : ℕ) :
    Nonempty (Arrival (F.T.delay v) bg y P F.a b F.X k) := by
  obtain ⟨φ,hφ,hb,he,hf⟩ := h.2.2.1
  have ht := F.tests.delay v
  rw [he] at ht
  exact Arrival.make (hf.delay v) (hφ.mono_left (F.T.delay_le v _ _)) hb ht.read

variable [m.NeBot] (h : Arrival T bg y P a b Z k)
include h

lemma Arrival.overlap (i : Fin (n+1)) (η : ℝ) (hη : 0<η) :
    T.flank i 0 ≤ h.target.part A (U+1) i η ⊓ h.target.part A (U+1) (prev i) η := by
  let δ := min 1 (η/2)
  have hd : δ ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos (half_pos hη),min_le_left ..⟩
  have he : δ<η := (min_le_right ..).trans_lt (half_lt_self hη)
  exact le_inf ((T.flank_active i 0 hd).trans (h.active _ _ hd _ he))
    ((T.flank_child_active i 0 hd).trans (h.active _ _ hd _ he))

lemma Arrival.zero_slot : ∀ᶠ x in T.flank 0 0,(Z 0 x).1 0=(Z 1 x).1 0 := by
  rw [h.bottom]
  filter_upwards [(h.read 0).joint (.inl rfl) (.inr rfl)] with x hx
  change Z 1 x=_ at hx
  rw [hx,Profile.regained,h.anchor,h.place]
  simp only [Layout.jointPoint,L.jointPath_free L.zero_free (fun _ _ => 0),comp_apply]

end Hilbert16.Flags.RealProfile
