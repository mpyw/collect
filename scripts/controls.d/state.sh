# The controls of Remember and Partition. Sourced by scripts/controls.sh,
# which has control. The test of the world state is run alone, so that a
# control is caught by it.
state_test=(go test -tags leanmodel -count=1 -run '^TestGoAgreesWithLeanState$' ./internal/leanmodel/)

control "state: Remember keeps no value it read" remember.go \
    's/\tr\.kept = append\(r\.kept, v\)\n/\t_ = v\n/' \
    "${state_test[@]}"
control "state: Remember reads the source again after its end" remember.go \
    's/\t\tr\.done = true\n\t\treturn zero, false/\t\tr.next = nil\n\t\treturn zero, false/' \
    "${state_test[@]}"
