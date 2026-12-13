import GameTheory.General.Block

/-! Connectivity implies uniformly accurate travel in a bounded time
window. The proof propagates an error factor backward along a path.
A factor strictly below one can be repeated geometrically. All choices
of profiles are made by the players, with no public lottery. -/
noncomputable section
open Function Set Finset Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)]
  [Fintype I] [DecidableEq I] [Fintype S] (G : Game S A)

def trans (s : S) (x : Profile A) : Law S :=
  ⟨fun t => (joint x).avg (fun a => (G.q s a).val t),
    fun t => Law.lower _ (fun a => (G.q s a).nn t), by
      rw [← Law.sum (joint x) univ (fun t a => (G.q s a).val t)]
      simp⟩

theorem trans_avg (s : S) (x : Profile A) (f : S → ℝ) :
    (G.trans s x).avg f = (joint x).avg (fun a => (G.q s a).avg f) := by
  change (∑ t, (joint x).avg (fun a => (G.q s a).val t) * f t) = _
  simp only [← Law.mul_right,← Law.sum (joint x) univ (fun t a => (G.q s a).val t * f t)]
  rfl

def Arrow (B : Set S) (m : S → I → ℝ) (v : I → ℝ) (e : ℝ) (s t : S) : Prop :=
  s ∈ B ∧ ∃ x, G.Legal B m v e s x ∧ 0 < (G.trans s x).val t

def Communicates (B : Set S) (m : S → I → ℝ) (v : I → ℝ) (e : ℝ) : Prop :=
  ∀ s ∈ B, ∀ t ∈ B, Relation.ReflTransGen (G.Arrow B m v e) s t

variable {G} {B : Set S} {m : S → I → ℝ} {v : I → ℝ} {e : ℝ}
  {s t : S} {x : S → Profile A}

theorem block_step (hb : G.Normal) {y : Profile A} (hs : s ∈ B)
    (hy : G.Legal B m v e s y) {k : ℕ} {w : I → ℝ} (f : S → ℝ)
    (h : ∀ t ∈ B, G.BlockAt B m v e k t w (f t)) :
    G.BlockAt B m v e (k+1) s w (1 + (G.trans s y).avg f) := by
  have h' (t) : ∃ σ, t ∈ B → G.Safe B m v e k t σ ∧ ∀ i, |G.total k t σ i - w i| ≤ f t := by
    by_cases ht : t ∈ B
    · obtain ⟨σ,hσ,hh⟩ := h t ht
      exact ⟨σ,fun _ => ⟨hσ,hh⟩⟩
    · exact ⟨constBehavior y,fun h => (ht h).elim⟩
  choose ρ hρ using h'
  let σ := prepend (fun _ : S => y) (fun _ _ => start ρ)
  refine ⟨σ,⟨hs,hy,fun a ha t ht => Safe.start ρ (hρ _ (hy.1 a ha t ht)).1⟩,fun i => ?_⟩
  have ht : G.total (k+1) s σ i = (joint y).avg
      (fun a => G.r s a i + (G.q s a).avg fun t => G.total k t (ρ t) i) := by
    simp only [total_step,σ,after_prepend,total_start]
    rfl
  have hl := (joint y).mono_pos (f := fun a => -1 + (G.q s a).avg fun t => w i - f t)
    (g := fun a => G.r s a i + (G.q s a).avg fun t => G.total k t (ρ t) i)
    (fun a ha => add_le_add (by linarith [(hb s a i).1]) (Law.mono_pos _ fun t ht => by
      linarith [(abs_le.mp ((hρ t (hy.1 a ha t ht)).2 i)).1]))
  have hu := (joint y).mono_pos (g := fun a => 1 + (G.q s a).avg fun t => w i + f t)
    (f := fun a => G.r s a i + (G.q s a).avg fun t => G.total k t (ρ t) i)
    (fun a ha => add_le_add (hb s a i).2 (Law.mono_pos _ fun t ht => by
      linarith [(abs_le.mp ((hρ t (hy.1 a ha t ht)).2 i)).2]))
  rw [ht,abs_le,trans_avg]
  simp only [Law.add,Law.sub,Law.const] at hl hu ⊢
  constructor <;> linarith

/-- If an L+n stage block has worst error n+D, a travel attempt taking
k additional stages gives error at most n+k+pD for the target forecast. -/
def Attempt (G : Game S A) (B : Set S) (m : S → I → ℝ) (v : I → ℝ) (e : ℝ)
    (x : S → Profile A) (s t : S) (k : ℕ) (p : ℝ) : Prop :=
  ∀ (L n : ℕ) (D : ℝ), 0 ≤ D →
    G.Block B m v e (L+n) (G.total L t (stationary x)) (n+D) →
    G.BlockAt B m v e (L+n+k) s (G.total L t (stationary x)) (n+(k:ℝ)+p*D)

theorem Attempt.weaken (hb : G.Normal) (hx : ∀ s ∈ B, G.Legal B m v e s (x s))
    {k K : ℕ} {p P : ℝ} (h : G.Attempt B m v e x s t k p) (hk : k ≤ K) (hp : p ≤ P) :
    G.Attempt B m v e x s t K P := by
  intro L n D hD hu
  have h' := (h L n D hD hu).pad hb hx (K-k)
  rw [Nat.add_assoc,Nat.add_sub_of_le hk,Nat.cast_sub hk] at h'
  exact h'.mono (by linarith [mul_le_mul_of_nonneg_right hp hD])

theorem attempt_path (hb : G.Normal) (hx : ∀ s ∈ B, G.Legal B m v e s (x s))
    (ht : t ∈ B) (path : Relation.ReflTransGen (G.Arrow B m v e) s t) :
    ∃ (k : ℕ) (p : ℝ), 0 ≤ p ∧ p < 1 ∧ G.Attempt B m v e x s t k p := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨0,0,le_rfl,zero_lt_one,fun L n _ _ _ => ?_⟩
    have h : G.BlockAt B m v e L t (G.total L t (stationary x)) 0 :=
      ⟨stationary x,safe_stationary hx L ht,fun i => by simp⟩
    simpa only [zero_mul,Nat.cast_zero,add_zero,zero_add] using h.pad hb hx n
  | @head s u arrow _ ih =>
    obtain ⟨hs,y,hy,hyu⟩ := arrow
    obtain ⟨k,p,hp,hp1,hk⟩ := ih
    let q := G.trans s y
    let a : S → ℝ := fun z => if z = u then p else 1
    have ha : 0 ≤ q.avg a := q.lower (fun z => by unfold a; split <;> linarith)
    have ha1 : q.avg a < 1 := by
      have hh := q.pos_term (f := fun z => 1 - a z)
        (fun z => by dsimp only [a]; split <;> linarith) hyu
        (by simp only [a,if_pos rfl]; linarith)
      rw [Law.sub,Law.const] at hh
      linarith
    refine ⟨k+1,q.avg a,ha,ha1,fun L n D hD hu => ?_⟩
    let f : S → ℝ := fun z => n+(k:ℝ)+a z*D
    have hf (z) (hz : z ∈ B) :
        G.BlockAt B m v e (L+n+k) z (G.total L t (stationary x)) (f z) := by
      by_cases he : z = u
      · subst z; simpa only [f,a,if_pos rfl] using hk L n D hD hu
      · exact ((hu z hz).pad hb hx k).mono (by unfold f a; rw [if_neg he]; linarith)
    rw [← Nat.add_assoc]
    apply (block_step hb hs hy f hf).mono
    change 1 + q.avg f ≤ _
    unfold f
    rw [Law.add,Law.const,Law.mul_right,Nat.cast_succ]
    linarith

theorem uniform_attempt (hb : G.Normal) (hx : ∀ s ∈ B, G.Legal B m v e s (x s))
    (hn : B.Nonempty) (hconn : G.Communicates B m v e) :
    ∃ (k : ℕ) (p : ℝ), 0 ≤ p ∧ p < 1 ∧
      ∀ s ∈ B, ∀ t ∈ B, G.Attempt B m v e x s t k p := by
  letI : Nonempty B := hn.to_subtype
  choose l r hr hr1 h using fun z : B × B =>
    attempt_path hb hx z.2.property (hconn z.1 z.1.property z.2 z.2.property)
  obtain ⟨w,_,hw⟩ := univ.exists_max_image l univ_nonempty
  obtain ⟨u,_,hu⟩ := univ.exists_max_image r univ_nonempty
  refine ⟨l w,r u,hr u,hr1 u,fun s hs t ht => ?_⟩
  let z : B × B := (⟨s,hs⟩,⟨t,ht⟩)
  exact Attempt.weaken hb hx (h z) (hw z (mem_univ _)) (hu z (mem_univ _))

theorem travel (hb : G.Normal) (hx : ∀ s ∈ B, G.Legal B m v e s (x s))
    (hn : B.Nonempty) (hconn : G.Communicates B m v e) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ L : ℕ, ∀ t ∈ B, G.Block B m v e (L+M)
      (G.total L t (stationary x)) (M+δ*L) := by
  obtain ⟨k,p,hp,hp1,h⟩ := uniform_attempt hb hx hn hconn
  obtain ⟨l,hl⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hp hp1).eventually
    (gt_mem_nhds hδ)).exists
  refine ⟨l*k,fun L t ht => ?_⟩
  have all (n : ℕ) : G.Block B m v e (L+n*k)
      (G.total L t (stationary x)) ((n*k:ℕ) + p^n * (L:ℝ)) := by
    induction n with
    | zero =>
      intro s hs
      simp only [zero_mul,add_zero,Nat.cast_zero,zero_add,pow_zero,one_mul]
      refine ⟨stationary x,safe_stationary hx _ hs,fun i => ?_⟩
      obtain ⟨hl,hu⟩ := G.total_range hb L s (stationary x) i
      obtain ⟨hl',hu'⟩ := G.total_range hb L t (stationary x) i
      rw [abs_le]
      constructor <;> linarith
    | succ n ih =>
      intro s hs
      rw [Nat.succ_mul,← Nat.add_assoc,Nat.cast_add,pow_succ',mul_assoc]
      exact h s hs t ht L (n*k) (p^n * L) (by positivity) ih
  exact fun s hs => (all l s hs).mono (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg L)))

end SG.Game
