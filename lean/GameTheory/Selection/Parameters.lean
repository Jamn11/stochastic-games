import GameTheory.Selection.Compare

/-! One-stage and limiting hypotheses on the parameters. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S Z Y : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {D T : Set S} {s : S} {v : I → ℝ} {z : S → I → ℝ}
  {x y : Profile A} {i : I} {b : A i} {η t l : ℝ} {C : Smoothing I η} {α : I → ℝ}

def Parameters (G : Game S A) (t : ℝ) (α : I → ℝ) :=
  ∃ l, G.Tuning t l ∧ ∀ i, α i ∈ Ioc (0:ℝ) l

theorem Tuning.common (h : G.Tuning t l) : G.Parameters t (fun _ => l) :=
  ⟨l,h,fun _ => ⟨h.disc.1,le_rfl⟩⟩

theorem Parameters.small (h : G.Parameters t α) : t ∈ Ioc (0:ℝ) 1 :=
  let ⟨_,h,_⟩ := h
  ⟨h.pos,h.small⟩

theorem Parameters.unit (h : G.Parameters t α) (i : I) : α i ∈ Ioc (0:ℝ) 1 :=
  let ⟨_,h,ha⟩ := h
  h.le (ha i)

theorem Parameters.close (h : G.Parameters t α) (i : I) (s : S) (x : Profile A) :
    |G.adv i (α i) s x - G.V s x i| ≤ t^8 :=
  let ⟨_,h,ha⟩ := h
  h.close _ (ha i) i s x

structure Approach (G : Game S A) (L : Filter Z) (τ : Z → ℝ) (a : Z → I → ℝ) : Prop where
  zero : Tendsto τ L (𝓝 0)
  good : ∀ᶠ k in L, G.Parameters (τ k) (a k)

variable {L : Filter Z} {τ : Z → ℝ} {a : Z → I → ℝ} {u : Z → Profile A}

theorem Approach.comp (h : G.Approach L τ a) {l : Filter Y} {m : Y → Z} (hm : Tendsto m l L) :
    G.Approach l (τ ∘ m) (a ∘ m) := ⟨h.zero.comp hm,hm.eventually h.good⟩

theorem Approach.pos (h : G.Approach L τ a) : ∀ᶠ k in L, 0 < τ k :=
  h.good.mono fun _ hp => hp.small.1

theorem Approach.adv (h : G.Approach L τ a) (hu : Tendsto u L (𝓝 x)) (i : I) (s : S) :
    Tendsto (fun k => G.adv i (a k i) s (u k)) L (𝓝 (G.V s x i)) := by
  have hv := tendsto_pi_nhds.mp (G.V_limit s hu) i
  have ht : Tendsto (fun k => τ k ^ 8) L (𝓝 0) := by simpa using h.zero.pow 8
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hv.sub ht : Tendsto (fun k => G.V s (u k) i - τ k^8) L _)
    (by simpa using hv.add ht : Tendsto (fun k => G.V s (u k) i + τ k^8) L _) ?_ ?_
  · exact h.good.mono fun k hp => by linarith [(abs_le.mp (hp.close i s (u k))).1]
  exact h.good.mono fun k hp => by linarith [(abs_le.mp (hp.close i s (u k))).2]

variable [∀ i, Nonempty (A i)]

def Chosen (G : Game S A) (D : Set S) (s : S) (v : I → ℝ) (z : S → I → ℝ)
    (η t : ℝ) (α : I → ℝ) (x : Profile A) (i : I) :=
  ∀ b, G.aux D s v z η t x i (α i) (force x i b) ≤ G.aux D s v z η t x i (α i) x

theorem Chooses.support (h : G.Chooses D s v z η t α x) (hb : 0 < (x i).val b) :
    G.key D s v z η t x i (α i) b = (x i).avg (G.key D s v z η t x i (α i)) :=
  (x i).on_support (h i) hb

theorem Chooses.floor (h : G.Chooses D s v z η t α x) (hf : G.Floor η s v i) :
    G.Chosen D s v z η t α x i := by
  intro b
  have he := h i b
  rw [show G.key D s v z η t x i (α i) = fun b => G.aux D s v z η t x i (α i) (force x i b) from funext fun _ => hf.key] at he
  rw [G.multi_aux.at_value x i]
  exact he

theorem Chosen.support (h : G.Chosen D s v z η t α x i) (hb : 0 < (x i).val b) :
    G.aux D s v z η t x i (α i) (force x i b) = G.aux D s v z η t x i (α i) x := by
  have he := (G.multi_aux (D:=D) (s:=s) (v:=v) (z:=z) (η:=η) (t:=t) (x:=x) (i:=i)
    (α:=α i)).at_value x i
  exact ((x i).on_support (fun b => (h b).trans_eq he) hb).trans he.symm

theorem Chosen.nonneg (h : G.Chosen D s v z η t α x i) (hs : G.Site T C D s v z)
    (hp : G.Parameters t α) : 0 ≤ G.aux D s v z η t x i (α i) x := by
  have hg : Secures i (G.guard η s v t x i (α i)) :=
    Shield.secure _ (drive_pos hp.small.1).le (G.multi_adv _ _ _)
      (adv_secure hs.obs.bounded.normal (hp.unit i) _ _) _
  obtain ⟨b,hb⟩ := hg x
  exact (add_nonneg hb (hs.bonus_nn hp.small.2 i _)).trans (h b)

theorem Chosen.discount (h : G.Chosen D s v z η t α x i) (hs : G.Site T C D s v z)
    (hp : G.Parameters t α) : 0 ≤ G.adv i (α i) s x + G.bonus D s v z η t i x :=
  (h.nonneg hs hp).trans (add_le_add (Shield.le (drive_pos hp.small.1).le) le_rfl)

theorem Chosen.shortfall (h : G.Chosen D s v z η t α x i) (hs : G.Site T C D s v z)
    (hp : G.Parameters t α) {d : ℝ} (hd : 0 ≤ d)
    (ht : Shield.size A * G.drive η s v t x i ≤ 1)
    (hu : G.adv i (α i) s x + G.bonus D s v z η t i x ≤ G.drive η s v t x i * d^2)
    {j : I} (hj : j ≠ i) (b : A j) :
    -d - Shield.size A * G.drive η s v t x i - t^8 ≤ G.V s (force x j b) i := by
  have hn := h.nonneg hs hp
  unfold aux guard at hn
  have he := Shield.rival (drive_pos (G:=G) hp.small.1)
    (adv_bound hs.obs.bounded.normal (hp.unit i) i s) ht hd
    (show G.adv i (α i) s x - G.guard η s v t x i (α i) x ≤ _ from by
      unfold guard; linarith) hj b
  linarith [(abs_le.mp (hp.close i s (force x j b))).2]

end SG.Game
