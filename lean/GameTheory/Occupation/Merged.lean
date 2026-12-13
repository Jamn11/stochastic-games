import GameTheory.Occupation.Synchronize

/-! The invariant-law argument after a merger. -/
noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace SG.Game
variable {I S : Type} {A : I → Type} [∀ i, Fintype (A i)] [Fintype I] [DecidableEq I]
  [Fintype S] {G : Game S A} {B T : Set S} {s : S} {X : S → Profile A}
  {U : ℝ → S → Profile A} {δ : ℝ → S → I → ℝ} {p : Law S} {α t l : ℝ}

theorem invariant_exists (hb : B.Nonempty) (h : ∀ s ∈ B, G.Stays B s (X s)) :
    ∃ p : Law S, p.On B ∧ G.Invariant X p := by
  obtain ⟨p,hp⟩ := Law.renew_exists (G.matrix X) B (Law.uniformOn B hb) (left_mem_Icc.mpr zero_le_one)
  have he := Law.renew_restarts hp
  have hon := he.on (Law.uniform_on _ _)
  have hc : (p.chain (G.matrix X)).On B :=
    p.chain_on (fun s hs t ht => (h s (hon s hs)).support ht)
  refine ⟨p,hon,fun f => ?_⟩
  have hh := he f
  rw [sub_zero,one_mul,zero_mul,add_zero] at hh
  rw [hh]
  exact (Law.chain_avg p (G.matrix X) f).symm.trans (Law.cong _ (fun s hs => by
    simp only [Law.reset,if_pos (hc s hs),Law.dirac_avg]))

theorem Invariant.income (hi : G.Invariant X p) (ht : G.Tuning t l) (ha : α ∈ Ioc (0:ℝ) l)
    (hb : G.ClassSet T B) (hp : p.On B) (hs : s ∈ B) (i : I)
    (hd : ∀ s ∈ B, 0 ≤ G.adv i α s (X s)) :
    G.level s i - t^8 ≤ G.income X p i := by
  have he : 0 ≤ p.avg (fun s => G.adv i α s (X s)) :=
    p.lower_pos fun s hh => hd s (hp s hh)
  rw [adv_avg,Law.chain_avg] at he
  unfold matrix at he
  rw [hi] at he
  have hh : G.level s i - t^8 ≤ p.avg (G.value i α) := by
    apply p.lower_pos
    intro y hy
    rw [hb.equal _ hs y (hp y hy)]
    linarith [(abs_le.mp (ht.levels α ha i y)).1]
  apply hh.trans
  apply le_of_mul_le_mul_left _ ha.1
  linarith

variable [∀ i, Nonempty (A i)]

theorem Synced.collected (h : G.Synced B δ X U) (hn : G.Normal)
    (hb : G.Pool T B) (hr : G.Rates T δ) : G.Collected B X := by
  letI : Nonempty (Law S) := ⟨Law.uniformOn B hb.nonempty⟩
  obtain ⟨q,hq⟩ := select_eventually (h.holds.mono (fun _ hh =>
    invariant_exists hb.nonempty (fun s hs => (hh s hs).1)))
  obtain ⟨p,hp⟩ := vanish_limit q
  refine ⟨p,Law.On.limit hp (hq.mono fun _ hk => hk.1),
    invariant_limit h.conv hp (hq.mono fun _ hk => hk.2),fun s hs i => ?_⟩
  have hh : Tendsto (fun t : ℝ => G.level s i - t^8) vanish (𝓝 (G.level s i)) := by
    simpa using (vanish_tends.pow 8).const_sub (G.level s i)
  apply le_of_tendsto_of_tendsto hh (tendsto_pi_nhds.mp (G.income_limit h.conv hp) i)
  filter_upwards [h.holds,hq,scheduled hn,hr.range] with t ht hv hu hw
  apply hv.2.income hu (hw s i) hb.toClassSet hv.1 hs i
  intro r hr'
  rw [← hr.common t s r (by rw [hb.full s hs]; exact hr') i]
  exact (ht r hr').2 i

theorem Ready.merged {η : ℝ} {C : Smoothing I η} (hx : G.Ready B X)
    (hn : G.Normal) (hr : G.Rates T δ) (hc : G.Pool T B)
    (hs : ∀ s ∈ B, G.Source T C B δ s (X s))
    (ht : ∀ s ∈ B, Thin (G.component B s (X s))) : G.StaysSome T G.level := by
  obtain ⟨_,hu⟩ := hx.synchronize hr hc hs ht
  exact (hu.collected hn hc hr).stays hc.toClassSet hx

end SG.Game
