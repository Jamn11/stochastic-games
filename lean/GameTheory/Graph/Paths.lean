import GameTheory.Graph.Bottom

/-! From support enlargement to communication at positive slack.
Edges of a marked class can be realized at its witness state. -/
noncomputable section
open Set Function Filter Topology Relation
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {T D B : Set S} {s t : S} {L : Labels S A} {X : Reps S A}
  {η e d : ℝ} {C : Smoothing I η} {v : I → ℝ} {x y : Profile A} {q : Law S}

theorem Test.near (h : G.Test G.level s x v d) (he : d < e) :
    ∀ᶠ y in 𝓝 x, G.Test G.level s y v e := by
  simp only [test_iff] at h ⊢
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro b
  have ht := G.compare_limit s (tendsto_id : Tendsto id (𝓝 x) (𝓝 x))
    (tendsto_const_nhds (x:=G.level)) i b
  exact (ht.eventually (gt_mem_nhds ((h i b).trans_lt
    (add_lt_add_left he _)))).mono fun _ hh => hh.le

theorem Test.enlarge (h : G.Test G.level s x v d) (he : d < e)
    (hy : G.Stays D s y) (hx : Extends y x) :
    ∃ u, G.Legal D G.level v e s u ∧ Extends u y := by
  have hn := h.near he
  have hu : Tendsto (fun r => blend x y (clamp r)) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    have hc := blend_continuous (continuous_const (y:=x)) (continuous_const (y:=y)) clamp_continuous
    have h₀ : clamp 0 = 0 := clamp_in 0
    simpa only [h₀,blend_zero] using (hc.continuousAt (x:=0)).continuousWithinAt.tendsto
      (s:=Ioi (0:ℝ))
  obtain ⟨r,hr,hh⟩ := ((hu.eventually hn).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  refine ⟨_,⟨hy.sub (hx.blend (extends_self y) _),hr⟩,?_⟩
  intro i b hb
  have h₁ : (clamp r).val = r :=
    congrArg Subtype.val (clamp_in (⟨r,Ioo_subset_Icc_self hh⟩ : unitInterval))
  simp only [blend,Law.mix,h₁]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hh.2.le) ((x i).nn _))
    (mul_pos hh.1 hb)

theorem Test.arrow (h : G.Test G.level s x v d) (he : d < e) (hs : s ∈ D)
    (hy : G.Stays D s y) (hx : Extends y x) (ht : 0 < (G.trans s y).val t) :
    G.Arrow D G.level v e s t := by
  obtain ⟨u,hu,he⟩ := h.enlarge he hy hx
  obtain ⟨a,ha,hh⟩ := G.trans_pos.mp ht
  exact ⟨hs,u,hu,G.trans_pos.mpr ⟨a,he.support ha,hh⟩⟩

theorem Mark.path (h : G.Mark T B q) (hb : B ⊆ D) (hq : q.On D) (hs : s ∈ B)
    (he : 0 < e) (hv : G.level s = v) (ht : 0 < q.val t) :
    ReflTransGen (G.Arrow D G.level v e) s t := by
  obtain ⟨hc,r,hr,x,hx,i,b,l,hp,_⟩ := h
  have hh := class_path hc hb hs hr he hv
  obtain ⟨a,_⟩ := (joint x).exists_pos
  have hₐ : update a i b i = b := update_self _ _ _
  have hu := unilateral hx.1 hp _ hₐ
  have hp' : (G.trans r (replaceAt x (update a i b) {i})).Depart B l q := by
    rw [replace_single,hₐ]; exact hp
  obtain ⟨α,hα,ha⟩ := (((pulse_zero x (update a i b) {i}).eventually
    (Test.near hx.2 he)).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  have hd := hu.pulse hp' ha
  have hs' : G.Stays D r (pulse x (update a i b) {i} α) := by
    apply G.stays_iff.mpr
    intro u htu
    by_cases h' : u ∈ B
    · exact hb h'
    exact hq u (hd.pull h' htu)
  rw [(hc.equal _ hr _ hs).trans hv] at hα
  exact .tail hh ⟨hb hr,_,⟨hs',hα⟩,hd.push ht⟩

theorem Web.communicates (h : G.Web T D L X)
    (hm : ∀ s ∈ D, G.level s = v) (hx : ∀ s B, G.Uses T D L s B →
      G.Test G.level s (X s B) v 0) (he : 0 < e) : G.Communicates D G.level v e := by
  intro s hs t ht
  have ho (a b) (ha : G.Edge T D L X a b) :
      ReflTransGen (G.Arrow D G.level v e) a b := by
    obtain ⟨hs,hh⟩ := ha
    rcases hh with hh|⟨hm',ht'⟩|⟨B,hb,y,hy,h₁,ht'⟩
    · exact class_path (G.cluster_class (h.live hs)) (h.whole a hs) (h.self hs) hh he (hm a hs)
    · exact hm'.spec.path (h.whole a hs) (h.routes a hs hm') (h.self hs) he (hm a hs) ht'
    exact .single ((hx _ _ hb).arrow he hs h₁ hy ht')
  have hh := h.strong s hs t ht
  clear ht
  induction hh with
  | refl => exact .refl
  | tail _ ha ih => exact ih.trans (ho _ _ ha)

theorem Web.agrees [∀ i, Nonempty (A i)] (h : G.Web T D L X) (H : G.Obstruction T η)
    (C : Smoothing I η) (hv : G.InAll D η v)
    (hx : ∀ s B, G.Uses T D L s B → G.Cap s η v (X s B)) : G.Agrees T C D v := by
  apply propagate_agree h.strong
  rintro s t ⟨hs,ht|⟨hm,ht⟩|⟨B,hb,y,hy,h₁,ht⟩⟩
  · have he := (G.cluster_class (h.live hs)).agrees H C (h.self hs) (hv s hs)
    exact (he t ht s (h.self hs)).mono fun _ hh _ => hh
  · exact hm.spec.propagates H C (h.self hs) (h.whole s hs) h.live (h.routes s hs hm) hv ht
  obtain ⟨_,u,hu,ht'⟩ := Test.arrow (hx _ _ hb) (by linarith [H.pos] : η/8 < η/2) hs h₁ hy ht
  exact hu.propagates H C h.live hs hv ht'

end SG.Game
