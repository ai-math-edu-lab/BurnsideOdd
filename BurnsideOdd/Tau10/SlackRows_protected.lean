import BurnsideOdd.Tau10.SlackRows_forward_row
import BurnsideOdd.Tau10.RowConstruction_entry

namespace BurnsideOdd.TenRows.SlackRows

open Classical RankCtx RankR Ind GapMid S71d RunCls WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem protected_caps (a : Layout w) (odd : n%2=1) (floor : 377≤n) (tight : Tight s.val w.V)
    (old : RowConstruction.Original a) (live : ∀ d,(a.arm d).lo<(a.arm d).hi) (t : Trims a)
    (blocked : ∀ d, ¬RowConstruction.Reader (ctxR s.val) (a.operand d) (RowConstruction.armPrefix a d)) (d : Bool) :
    net t d ≤ 2*bit (a.clipped d) := by
  classical
  by_cases cl : a.clipped d
  · simp only [bit,if_pos cl,Nat.mul_one]
    by_cases opp : a.clipped (!d)
    · have both : ∀ i,a.clipped i := by cases d <;> intro i <;> cases i <;> assumption
      exact (two_clip_caps a odd floor tight old both t blocked d).1
    obtain ⟨_,small⟩ := RowConstruction.clipped_caps a odd floor tight old d cl t
    have edge := RowConstruction.arm_edge a live d
    by_contra! big
    have phys := RowConstruction.net_add_debit a t d
    have nz : t.inner d≠0 := fun z => big.not_ge (small z)
    exact blocked d (RowConstruction.entry_reader a floor tight d (by omega) edge
      (fun _ _ _ => RowConstruction.mixed_no_raw a floor tight old d cl opp live) ((t.maxInner d cl).1.resolve_left nz))
  · have empty : (a.arm d).marks w=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact blocked d (RowConstruction.anchor_reader a odd floor tight old d cl (RowConstruction.arm_edge a live d) hi)
    simp [net,empty,bit,cl]

theorem selected_counts (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (d : Bool) : net r.trims d=2*bit (r.a.clipped d) := by
  have src := r.source
  rw [(parameters r key).1] at src
  have arms := both_arms r key
  have live : ∀ j,(r.a.arm j).lo<(r.a.arm j).hi := by intro j;cases j;exact arms.1;exact arms.2
  have cap := protected_caps r.a odd floor r.hypotheses.1 (RowConstruction.original_p _ src.2.2.2) live r.trims
    (selected_blocked r key floor)
  have eq := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at eq
  have := (parameters r key).2.2.2.2.2
  have := cap false
  have := cap true
  cases d <;> omega

open private seeds from BurnsideOdd.Tau10.SlackRows_turns in
theorem no_literal (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (h : PrepInput r.a.cuts r.a.ops)
    (fw : Forward r h) (lit : r.a.cuts.X=h.P++h.v++h.S) : False := by
  obtain ⟨b,bc,bo,_,sp,cl,⟨t⟩,recount⟩ := literal_recount r key floor h fw lit
  obtain ⟨other,oc,_,os,_,_,_,_,_,ll,rr,_⟩ := literal_layout r key h fw lit
  obtain ⟨pre,d,e,ρ,d₂,d₃,v₀,Y,e₁,e₂,K,tail,orig,_,mid,_,_,_,dep,p,_⟩ := fw
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have root := h.seam.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have pos := (ax.root_primitive _ root).length_pos
  obtain ⟨x,y⟩ := seeds h floor (by omega)
  have blocked := blocked_ends (b:=b) floor h bo (l:=[]) (r:=[]) (by simp [sp]) (by simp [sp])
    (S47.short_nil ax (by decide)) (S47.short_nil ax (by decide)) (by omega) (by omega)
  have old : RowConstruction.Original b := by
    left;rw [bc]
    obtain ⟨a,c,l,g⟩ := interior_visible r key
    simp only [orig,interior,List.append_nil,List.nil_append,List.length_append] at a c l g
    unfold twoOriginal visible project ProductCuts.rawEnd
    simp only [mid,List.length_append]
    omega
  have live : ∀ d,(b.arm d).lo<(b.arm d).hi := by
    have cut (j : ℕ) : b.bd j=other.bd j := by simp only [Layout.bd,bc,oc,sp,os]
    have eq (d : Bool) : b.arm d=other.arm d := by
      unfold Layout.arm Layout.slot Layout.span
      rw [cut,cut]
    intro d
    rw [eq]
    cases d
    · by_contra! no
      simp [Span.live,bit,no.not_gt] at ll
    · by_contra! no
      simp [Span.live,bit,no.not_gt] at rr
  have cap := protected_caps b odd floor r.hypotheses.1 old live t blocked
  have c := congrArg (fun u : Tuple => u.2.1) r.counts
  change r.b.clips=bit (r.a.clipped false)+bit (r.a.clipped true) at c
  have l := cap false
  have g := cap true
  rw [propext (cl false)] at l
  rw [propext (cl true)] at g
  have := recount t
  omega

theorem residual_forward (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (h : PrepInput r.a.cuts r.a.ops) (fw : Forward r h) :
    r.a.middleHousing=0 ∧ ¬r.a.clipped false := by
  have bound := r.housingBound
  have per := (parameters r key).2.2.2.2.1
  have vac : r.a.middleHousing=0 := by
    by_contra! used
    exact no_literal r key odd floor h fw (((occupied_donor r key floor (by omega) h).2 fw).2.2)
  refine ⟨vac,fun cl => vacant_forward_clip r key odd floor vac cl ?_ h fw⟩
  rw [selected_counts r key odd floor,bit,if_pos cl]

end BurnsideOdd.TenRows.SlackRows
