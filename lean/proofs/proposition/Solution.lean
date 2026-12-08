-- trureturing-ref: 83f09341cbb0bcc9a12ebf34cc5329ef751faf20
import Target
import D5.S3.Arith.Additive.HooshmandG2Forward

theorem wishpool_solution : wishpool_target_prop := by
  intro G group countable infinite A nonempty cover noEquality
  exact (D5.S3.Arith.Additive.HooshmandG2Forward.result G A nonempty cover noEquality).2
