module

public import Hilbert16.Flags.TravelCut

@[expose] public section

/-! All orders on each individual ray follow by delaying one
constant family of receding samples. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.TestPath
open Expansion Gluing Transfer
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  {D : L.TestPath a b A B U p drift} {i : Fin (n+1)} {ε : ℝ}
  {Y : Type} {J K : Set Y} {R : Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}


variable (D) (k : ℕ) (W : Fin (n+1) → ℂ → ℂ) (X : ℕ → ℂ → Point n Y)
variable {q : ℕ} {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}

local notation "T" => D.moving.delay k
local notation "ω" => (fun i => W i ∘ Prod.snd)
local notation "ξ" => (fun j => X j ∘ Prod.snd)

theorem picks_delayed (hc : ((T).collars i 0).Picks (fun x => W i x.2)
    (Moving.raw (fun _ => R) w) (Moving.child (fun _ => R) w) I t) :
    (D.collarData i).collars.Picks (W i) (R.band w) (R.child w) I t := by
  intro s hs hst h
  have he := hc s hs hst fun u hu hus => by
    obtain ⟨c,hc,he⟩ := h u hu hus
    refine ⟨c,hc,?_⟩
    filter_upwards [he] with ε he
    obtain ⟨C,hC⟩ := he
    exact ⟨C,(D.moving_lift hC).filter_mono (D.moving.delay_le _ _ _)⟩
  filter_upwards [he] with ε he
  obtain ⟨c,hc,C,hC⟩ := he
  obtain ⟨u,hu⟩ := ((T).fixed hC).exists
  exact ⟨c,hc,C,hu⟩

def journey (J : Set Y) (F : Tree n Y q) : Bands (J → ℂ) where
  band w z := F.rows w (X (q-w.length) z)
  array w y := F.marked w y

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem arrive (hm : Moving.Reads (β:=ℝ) ξ (fun _ => R) w (.step V S H))
    (hl : Tree.Legal J (.step V S H)) (hf : (T).Travel ω ξ (.step V S H) hq)
    (hk : K ⊆ J) (ho : (T).Endpoints ξ K) (s : ℝ) : D.Incoming R (top hq) w s := by
  refine ⟨fun hi => ?_,fun hi => ?_,fun hi hz => ?_⟩
  · have ht := Moving.Travel.incoming (hf.2.1 s) hi
    rw [Tree.next,← hm.child] at ht
    exact ⟨hm.valid 0 [s],D.patchable_delayed k ht⟩
  · have hu : q = 0 := congrArg Fin.val hi
    subst q
    filter_upwards [(hm.next s).bounded (hl.2 s) hk ho] with ε he
    obtain ⟨C,hC⟩ := he
    obtain ⟨u,hu⟩ := ((T).fixed hC).exists
    exact ⟨C,hu⟩
  have hu : q = 0 := congrArg Fin.val hi
  subst q
  have ht : ∀ y ∈ J, ∀ σ,(H s).sideArray σ [] y = 0 := by
    intro y hy
    have he := hm.array 0 [s] ⟨y,hy⟩
    rw [hz] at he
    exact Tree.marked_eq_zero.mp he.symm
  filter_upwards [(hm.next s).terminal_zero hk ho ht] with ε he
  obtain ⟨u,hu⟩ := ((T).fixed he).exists
  exact hu

theorem selections_delayed {F : Tree n Y (n+1)} (hl : F.Legal J)
    (hf : (T).Travel ω ξ F le_rfl) (hk : K ⊆ J) (ho : (T).Endpoints ξ K) (hs : (T).Similar ω) :
    D.Selections W (journey X J F) := by
  have hm : Moving.Reads (β:=ℝ) ξ (fun _ => journey X J F) [] F := Moving.reads_journey _ _ _
  intro i w hw _ hz t _
  obtain ⟨Q,hq,hm,hl,hf⟩ := hm.locate hl hf w (b:=i.val+1) (by omega)
  have hh : Q.Null J := by
    intro u y hy
    have he := hm.array 0 u ⟨y,hy⟩
    rw [List.nil_append,hz u] at he
    exact Tree.marked_eq_zero.mp he.symm
  cases Q with
  | step V S H =>
    have hcut := hm.cut hl hf hk ho hs (fun s (_ : s < t) => Tree.null_step.mp hh s)
    refine ⟨t,Tree.budget S t,le_rfl,hcut.mem,D.picks_delayed k W (hcut.pick 0),?_⟩
    exact fun s _ _ => D.arrive k W X hm hl hf hk ho s


end Hilbert16.Flags.Layout.TestPath
