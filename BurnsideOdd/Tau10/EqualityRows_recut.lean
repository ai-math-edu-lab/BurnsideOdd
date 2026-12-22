import BurnsideOdd.Tau10.EqualityRows_literal
import BurnsideOdd.Tau10.SlackRows_protected

namespace BurnsideOdd.TenRows.EqualityRows

open Classical RankR RankCtx Ind GapMid WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem p_live (r : RealizedRow w true) (kind : r.kind=.P) :
    ∀ d, (r.a.arm d).lo < (r.a.arm d).hi := by
  have src := r.source
  rw [kind] at src
  have ar := congrArg (fun u : Tuple => u.2.2.1) r.counts
  change r.b.arms=(r.a.arm false).live+(r.a.arm true).live at ar
  rw [src.2.1] at ar
  unfold Span.live bit at ar
  intro d
  cases d <;> split_ifs at ar <;> omega

theorem p_individual (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n)
    (kind : r.kind=.P) (eq : r.b.marks=2*r.b.clips) (d : Bool) :
    net r.trims d=2*bit (r.a.clipped d) := by
  have src := r.source
  rw [kind] at src
  have live := p_live r kind
  have cap := SlackRows.protected_caps r.a odd floor r.hypotheses.1 (RowConstruction.original_p _ src.2.2.2)
    live r.trims (RowConstruction.p_factors floor src.2.2.2 (RowConstruction.ordinary_visible floor r.hypotheses.1 live))
  have ct := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at ct
  have := cap false
  have := cap true
  cases d <;> omega

theorem recut_original (r : RealizedRow w true) (kind : r.kind=.P) : twoOriginal r.a.cuts := by
  have src := r.source
  rw [kind] at src
  rcases RowConstruction.original_p _ src.2.2.2 with orig | ⟨l,e⟩
  · exact orig
  have al := p_live r kind false
  have ar := p_live r kind true
  change visible w (r.a.bd 0)<visible w (r.a.bd 1) at al
  change visible w (r.a.bd 5)<visible w (r.a.bd 6) at ar
  obtain ⟨z,six⟩ := RowConstruction.bd_ends r.a
  rw [z] at al
  rw [six] at ar
  have sp := congrArg List.length r.a.spell
  have raw := congrArg List.length r.a.cuts.win.1.2.2.2.1.1.2.2.2.2.2.1.1
  simp [Spelling.words,l,e] at sp
  simp only [List.length_append] at raw
  constructor
  · simpa [Layout.bd,Spelling.words,l] using al
  · have bd : r.a.bd 5=project r.a.cuts (r.a.cuts.left.length+r.a.cuts.middle.length) := by
      unfold Layout.bd
      congr 1
      simp [Spelling.words,l]; omega
    rwa [bd] at ar

theorem no_equality_literal (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n)
    (kind : r.kind=.P) (h : PrepInput r.a.cuts r.a.ops) (word : r.a.cuts.X=h.P++h.v++h.S)
    (same : r.a.cuts.right=h.S) (hit : w.mark <:+: r.a.p.forward) : False := by
  let b := literal_layout r.a h word
  obtain ⟨_,_,_,al,ar,l,q⟩ := literal_endpoints r kind h word same hit
  have live : ∀ d, (b.arm d).lo < (b.arm d).hi := by
    intro d
    cases d <;> by_contra! no
    · change (b.arm false).live=1 at al
      simp [Span.live,bit,no.not_gt] at al
    · change (b.arm true).live=1 at ar
      simp [Span.live,bit,no.not_gt] at ar
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have tg := h.seam.2.2.2.2.2.2.2.2.1
  have vis : S47.Short (ctxR s.val) 12 h.v := RowConstruction.ordinary_visible (a:=b) floor r.hypotheses.1 live
  have ⟨frac,cost⟩ : (ctxR s.val).IsFrac h.v ∧ n*h.a.length≤h.u.length+53*h.a.length := by
    rcases tg.compl with low | ⟨eq,N,pref⟩
    · have fr : FracPower (winv (ctxR s.val).inv h.a) h.v :=
        ⟨n,(show h.v <+: _ from ⟨_,low.append_winv⟩).isInfix⟩
      have hr := ax.root_inv _ tg.root
      have small := vis _ hr _ (List.infix_refl _) fr
      rw [winv_length] at small
      have sz := low.length
      change h.u.length+h.v.length=n*h.a.length at sz
      exact ⟨⟨_,hr,fr⟩,by omega⟩
    · have sz := congrArg List.length eq
      simp only [List.length_append,length_flatten_replicate] at sz
      change h.u.length=n*h.a.length+h.v.length at sz
      exact ⟨⟨_,tg.root,N,pref.isInfix⟩,by omega⟩
  obtain ⟨x,y⟩ := RowConstruction.ends_eleven (a:=r.a) floor h cost
  have block := SlackRows.blocked_ends (b:=b) floor h rfl (l:=[]) (r:=[]) (by simp [b,literal_layout])
    (by simp [b,literal_layout]) (S47.short_nil ax (by decide)) (S47.short_nil ax (by decide)) x y
  obtain ⟨t⟩ := RowConstruction.trims_exist b
  have cap := SlackRows.protected_caps b odd floor r.hypotheses.1 (Or.inl (recut_original r kind)) live t block
  have nil : (ctxR s.val).IsFrac [] := ⟨_,tg.root,0,List.nil_infix⟩
  have parents : RowConstruction.Parents w b.p := ⟨Or.inl rfl,Or.inl rfl,frac,nil,Or.inr rfl⟩
  let B := RowConstruction.budget b floor parents t
  have dem := B.demand
  have ends := B.ends
  have per := B.perMax
  have ar2 := B.armMax
  have left := cap false
  have right := cap true
  change (b.slot 1).live=0 at l
  change (b.slot 3).live=0 at q
  dsimp only [B,RowConstruction.budget,RowConstruction.clips,RowConstruction.sides] at dem ends per ar2
  omega

end BurnsideOdd.TenRows.EqualityRows
